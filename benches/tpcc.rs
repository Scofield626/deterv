//! TPC-C over the pessimistic, optimistic, and Block-STM runtimes, with every row
//! access of the five transaction profiles. Pessimistic tasks declare their footprint
//! from their inputs alone, so data-dependent accesses are over-declared: Order-Status
//! and Stock-Level declare their district's order slots, Stock-Level also its
//! warehouse's stock rows, and Delivery its warehouse's order slots and customers.
//! With `--declare exact`, they declare exactly what they access, as a sequencer
//! that tracks the order and delivery columns that locate rows would.
//! Compiled via `scripts/verus-tpcc.sh`.
#[path = "../framework/mod.rs"]
pub mod framework;
#[path = "../tests/support/runtime.rs"]
mod runtime;
#[path = "../verified_optimistic_rt/mod.rs"]
pub mod verified_optimistic_rt;
#[path = "../verified_rt/mod.rs"]
pub mod verified_rt;

#[macro_use]
#[path = "support/kv.rs"]
mod kv;
#[path = "support/optimistic.rs"]
mod optimistic;
#[path = "support/runner.rs"]
mod runner;
#[path = "support/workload.rs"]
mod workload;

use deterv::unverified_rt;

// See compare.rs for the allocator settings.
#[global_allocator]
static ALLOCATOR: tikv_jemallocator::Jemalloc = tikv_jemallocator::Jemalloc;

#[allow(non_upper_case_globals)]
#[export_name = "_rjem_malloc_conf"]
pub static malloc_conf: &[u8] = b"dirty_decay_ms:-1,muzzy_decay_ms:-1\0";

use kv::{declare, list, num, sweep, Common, Replay};
use workload::{die, Lcg};

const DISTRICTS: u64 = 10;
/// Order slots per district; a New-Order evicts the order RING ids before it.
const RING: u64 = 128;
/// District fields, then its customers and order slots. Ids start at 1.
const D_YTD: u64 = 0;
const D_NEXT: u64 = 1;
/// Last delivered order: the NEW-ORDER table's minimum, minus one.
const D_DELIV: u64 = 2;
const D_FIELDS: u64 = 3;
/// Customer row and the latest-order index entry.
const C_ROW: u64 = 0;
const C_LAST: u64 = 1;
const CUST: u64 = 2;
/// Order slot: NEW-ORDER row, ORDER row, up to 15 ORDER-LINE rows.
const S_NEW: u64 = 0;
const S_ORDER: u64 = 1;
const S_LINES: u64 = 2;
const SLOT: u64 = S_LINES + 15;

/// Object ids: per warehouse, its year-to-date, its districts, then one stock
/// row per item; HISTORY rows follow the last warehouse. Immutable columns
/// (ITEM, taxes, discounts, names) are functions of the ids, outside the store.
#[derive(Clone, Copy)]
struct Layout {
    warehouses: u64,
    customers: u64,
    items: u64,
}

impl Layout {
    fn district_size(self) -> u64 {
        D_FIELDS + self.customers * CUST + RING * SLOT
    }
    fn ytd(self, w: u64) -> u64 {
        w * (1 + DISTRICTS * self.district_size() + self.items)
    }
    fn district(self, w: u64, d: u64) -> u64 {
        self.ytd(w) + 1 + d * self.district_size()
    }
    fn customer(self, w: u64, d: u64, c: u64) -> u64 {
        self.district(w, d) + D_FIELDS + c * CUST
    }
    fn slot(self, w: u64, d: u64, o: u64) -> u64 {
        self.customer(w, d, self.customers) + o % RING * SLOT
    }
    fn stock(self, w: u64, i: u64) -> u64 {
        self.district(w, DISTRICTS) + i
    }
    fn history(self, h: u64) -> u64 {
        self.ytd(self.warehouses) + h
    }
}

#[derive(Clone)]
enum Txn {
    /// Order `o` is assigned at sequencing. Lines are (supply warehouse, item,
    /// quantity) with distinct items; item `items` is unused and rolls back.
    NewOrder {
        w: u64,
        d: u64,
        c: u64,
        o: u64,
        lines: Vec<(u64, u64, u64)>,
    },
    /// The `h`-th Payment, which inserts HISTORY row `h`.
    Payment {
        w: u64,
        d: u64,
        cw: u64,
        cd: u64,
        c: u64,
        h: u64,
        amount: u64,
    },
    OrderStatus {
        w: u64,
        d: u64,
        c: u64,
    },
    Delivery {
        w: u64,
        carrier: u64,
    },
    StockLevel {
        w: u64,
        d: u64,
        threshold: u64,
    },
}

/// Rows pack their numeric columns; counters wrap within their bits.
fn get(v: u64, shift: u32, bits: u32) -> u64 {
    v >> shift & ((1 << bits) - 1)
}
fn add(v: u64, shift: u32, bits: u32, delta: u64) -> u64 {
    let mask = ((1 << bits) - 1) << shift;
    v & !mask | v.wrapping_add(delta << shift) & mask
}
/// STOCK: quantity, ytd, order count, remote count.
const QTY: (u32, u32) = (0, 7);
const S_YTD: (u32, u32) = (7, 24);
const S_CNT: (u32, u32) = (31, 16);
const S_REMOTE: (u32, u32) = (47, 16);
/// CUSTOMER: balance in cents, ytd payment, payment and delivery counts.
const BAL: (u32, u32) = (0, 32);
const C_YTD: (u32, u32) = (32, 16);
const C_PAID: (u32, u32) = (48, 8);
const C_DELIVERED: (u32, u32) = (56, 8);
/// ORDER: id, customer, line count, carrier.
const O_ID: (u32, u32) = (0, 32);
const O_C: (u32, u32) = (32, 16);
const O_LINES: (u32, u32) = (48, 4);
const O_CARRIER: u32 = 52;
/// ORDER-LINE: item, supply warehouse, quantity, amount, delivered.
const L_ITEM: (u32, u32) = (0, 21);
const L_AMOUNT: (u32, u32) = (37, 17);
const L_DELIVERED: u32 = 54;

fn hash(x: u64) -> u64 {
    let x = (x ^ x >> 30).wrapping_mul(0xbf58476d1ce4e5b9);
    let x = (x ^ x >> 27).wrapping_mul(0x94d049bb133111eb);
    x ^ x >> 31
}
/// Immutable columns: item price in cents, taxes and discount in basis points.
fn price(i: u64) -> u64 {
    100 + hash(i) % 9901
}
fn tax(x: u64) -> u64 {
    hash(x ^ 1 << 63) % 2001
}
fn discount(c: u64) -> u64 {
    hash(c ^ 1 << 62) % 5001
}

/// Every object the transaction may access in any state, sorted.
fn footprint(l: Layout, txn: &Txn) -> Vec<u64> {
    // Order slots of a district, each from field `from`.
    let ring = move |w: u64, d: u64, from: u64| {
        (0..RING).flat_map(move |s| l.slot(w, d, s) + from..l.slot(w, d, s) + SLOT)
    };
    let mut f: Vec<u64> = match *txn {
        Txn::NewOrder {
            w,
            d,
            c,
            o,
            ref lines,
        } => {
            let slot = l.slot(w, d, o);
            let stock = lines
                .iter()
                .filter(|&&(_, i, _)| i < l.items)
                .map(|&(sw, i, _)| l.stock(sw, i));
            [l.district(w, d) + D_NEXT, l.customer(w, d, c) + C_LAST]
                .into_iter()
                .chain(slot..slot + S_LINES + lines.len() as u64)
                .chain(stock)
                .collect()
        }
        Txn::Payment {
            w, d, cw, cd, c, h, ..
        } => vec![
            l.ytd(w),
            l.district(w, d) + D_YTD,
            l.customer(cw, cd, c) + C_ROW,
            l.history(h),
        ],
        Txn::OrderStatus { w, d, c } => {
            let cust = l.customer(w, d, c);
            [cust + C_ROW, cust + C_LAST]
                .into_iter()
                .chain(ring(w, d, S_ORDER))
                .collect()
        }
        Txn::Delivery { w, .. } => (0..DISTRICTS)
            .flat_map(|d| {
                let custs = (0..l.customers).map(move |c| l.customer(w, d, c) + C_ROW);
                [l.district(w, d) + D_DELIV]
                    .into_iter()
                    .chain(ring(w, d, S_NEW))
                    .chain(custs)
            })
            .collect(),
        Txn::StockLevel { w, d, .. } => [l.district(w, d) + D_NEXT]
            .into_iter()
            .chain(ring(w, d, S_ORDER))
            .chain(l.stock(w, 0)..l.stock(w, l.items))
            .collect(),
    };
    f.sort_unstable();
    f
}

/// The one transaction body every runtime and the reference execute, following
/// the TPC-C profiles; returns its output and writes.
fn execute(l: Layout, txn: &Txn, mut read: impl FnMut(u64) -> u64) -> (u64, Vec<(u64, u64)>) {
    match *txn {
        Txn::NewOrder {
            w, d, c, ref lines, ..
        } => {
            let dist = l.district(w, d);
            let o = read(dist + D_NEXT) + 1;
            let slot = l.slot(w, d, o);
            let mut writes = vec![(dist + D_NEXT, o)];
            let mut total = 0;
            for (k, &(sw, i, q)) in lines.iter().enumerate() {
                if i == l.items {
                    return (u64::MAX, Vec::new());
                }
                let s = l.stock(sw, i);
                let v = read(s);
                let qty = get(v, QTY.0, QTY.1);
                let qty = if qty >= q + 10 { qty - q } else { qty + 91 - q };
                let v = add(v & !0x7f | qty, S_YTD.0, S_YTD.1, q);
                let v = add(v, S_CNT.0, S_CNT.1, 1);
                writes.push((s, add(v, S_REMOTE.0, S_REMOTE.1, (sw != w) as u64)));
                let amount = q * price(i);
                total += amount;
                writes.push((
                    slot + S_LINES + k as u64,
                    i | sw << 21 | q << 33 | amount << 37,
                ));
            }
            let local = lines.iter().all(|&(sw, ..)| sw == w) as u64;
            writes.push((
                slot + S_ORDER,
                o | c << 32 | (lines.len() as u64) << 48 | local << 56,
            ));
            writes.push((slot + S_NEW, o));
            writes.push((l.customer(w, d, c) + C_LAST, o));
            let rate = (10_000 - discount(l.customer(w, d, c))) * (10_000 + tax(w) + tax(dist));
            (total * rate / 100_000_000, writes)
        }
        Txn::Payment {
            w,
            d,
            cw,
            cd,
            c,
            h,
            amount,
        } => {
            let (wy, dy) = (l.ytd(w), l.district(w, d) + D_YTD);
            let cust = l.customer(cw, cd, c) + C_ROW;
            let v = add(read(cust), BAL.0, BAL.1, amount.wrapping_neg());
            let v = add(add(v, C_YTD.0, C_YTD.1, amount), C_PAID.0, C_PAID.1, 1);
            let writes = vec![
                (wy, read(wy) + amount),
                (dy, read(dy) + amount),
                (cust, v),
                (l.history(h), amount | c << 32),
            ];
            (get(v, BAL.0, BAL.1), writes)
        }
        Txn::OrderStatus { w, d, c } => {
            let cust = l.customer(w, d, c);
            let mut out = read(cust + C_ROW);
            let o = read(cust + C_LAST);
            let slot = l.slot(w, d, o);
            let order = read(slot + S_ORDER);
            // Unless the customer has no order or it was evicted.
            if o > 0 && get(order, O_ID.0, O_ID.1) == o {
                for k in 0..get(order, O_LINES.0, O_LINES.1) {
                    out = out.wrapping_add(read(slot + S_LINES + k));
                }
            }
            (out.wrapping_add(order), Vec::new())
        }
        Txn::Delivery { w, carrier } => {
            let (mut out, mut writes) = (0, Vec::new());
            for d in 0..DISTRICTS {
                let dist = l.district(w, d);
                let mut o = read(dist + D_DELIV);
                loop {
                    let slot = l.slot(w, d, o + 1);
                    let order = read(slot + S_ORDER);
                    let id = get(order, O_ID.0, O_ID.1);
                    // Order o + 1 is not placed yet.
                    if id <= o {
                        break;
                    }
                    o += 1;
                    // Skip evicted orders.
                    if id == o {
                        read(slot + S_NEW);
                        writes.push((slot + S_NEW, 0));
                        writes.push((slot + S_ORDER, order | carrier << O_CARRIER));
                        let mut sum = 0;
                        for k in 0..get(order, O_LINES.0, O_LINES.1) {
                            let line = read(slot + S_LINES + k);
                            sum += get(line, L_AMOUNT.0, L_AMOUNT.1);
                            writes.push((slot + S_LINES + k, line | 1 << L_DELIVERED));
                        }
                        let cust = l.customer(w, d, get(order, O_C.0, O_C.1)) + C_ROW;
                        let v = add(read(cust), BAL.0, BAL.1, sum);
                        writes.push((cust, add(v, C_DELIVERED.0, C_DELIVERED.1, 1)));
                        out += 1;
                        break;
                    }
                }
                writes.push((dist + D_DELIV, o));
            }
            (out, writes)
        }
        Txn::StockLevel { w, d, threshold } => {
            let dist = l.district(w, d);
            let next = read(dist + D_NEXT);
            let mut items = Vec::new();
            for o in next.saturating_sub(19).max(1)..=next {
                let slot = l.slot(w, d, o);
                let order = read(slot + S_ORDER);
                if get(order, O_ID.0, O_ID.1) == o {
                    for k in 0..get(order, O_LINES.0, O_LINES.1) {
                        items.push(get(read(slot + S_LINES + k), L_ITEM.0, L_ITEM.1));
                    }
                }
            }
            items.sort_unstable();
            items.dedup();
            let low = items
                .iter()
                .filter(|&&i| get(read(l.stock(w, i)), QTY.0, QTY.1) < threshold)
                .count() as u64;
            (low, Vec::new())
        }
    }
}

/// Runs `txn` over `state`: its output, writes, and accessed objects, sorted.
fn trace(l: Layout, txn: &Txn, state: impl Fn(u64) -> u64) -> (u64, Vec<(u64, u64)>, Vec<u64>) {
    let mut accessed = Vec::new();
    let (out, writes) = execute(l, txn, |o| {
        accessed.push(o);
        state(o)
    });
    accessed.extend(writes.iter().map(|&(o, _)| o));
    accessed.sort_unstable();
    accessed.dedup();
    (out, writes, accessed)
}

/// Depth of a transaction in the chain of earlier ones sharing an object with it.
fn depth(last: &mut [u64], objects: &[u64]) -> u64 {
    let d = 1 + objects.iter().map(|&o| last[o as usize]).max().unwrap_or(0);
    for &o in objects {
        last[o as usize] = d;
    }
    d
}

struct Tpcc {
    txns: Vec<Txn>,
    requests: Vec<Vec<(u64, u64)>>,
    outputs: Vec<u64>,
    /// The loaded database, which absent objects read as.
    initial: &'static [u64],
    reference: Vec<u64>,
    /// Mean objects per transaction declared by the pessimistic runtime and touched by execute.
    declared: f64,
    touched: f64,
    /// Critical path in transactions over declared and over touched objects.
    path: [u64; 2],
}

fn generate(cfg: &Config) -> Tpcc {
    let (l, ws) = (cfg.layout, cfg.warehouses);
    let mut rng = Lcg::new(cfg.common.seed);
    let other = |rng: &mut Lcg, w: u64| match ws {
        1 => w,
        _ => (w + 1 + rng.gen_range(ws - 1)) % ws,
    };
    // NURand(A, 0, n - 1), with A scaled from 1023 per 3000 customers and 8191 per 100k items.
    let a = |n: u64, a: u64, spec: u64| (n * a / spec + 1).next_power_of_two() - 1;
    let (ac, ai) = (a(l.customers, 1023, 3000), a(l.items, 8191, 100_000));
    let (cc, ci) = (rng.gen_range(ac + 1), rng.gen_range(ai + 1));
    let nurand =
        |rng: &mut Lcg, a: u64, n: u64, c: u64| ((rng.gen_range(a + 1) | rng.gen_range(n)) + c) % n;
    // The sequencer assigns order ids; a rolled-back New-Order takes none.
    let mut next = vec![0; (ws * DISTRICTS) as usize];
    let mut new_order = |rng: &mut Lcg, w: u64, d: u64, c: u64, rollback: bool| {
        let mut lines: Vec<(u64, u64, u64)> = Vec::new();
        let n = 5 + rng.gen_range(11) as usize;
        while lines.len() < n {
            let i = nurand(rng, ai, l.items, ci);
            if lines.iter().all(|&(_, j, _)| j != i) {
                let sw = if rng.next_f64() < 0.01 {
                    other(rng, w)
                } else {
                    w
                };
                lines.push((sw, i, 1 + rng.gen_range(10)));
            }
        }
        let next = &mut next[(w * DISTRICTS + d) as usize];
        if rollback {
            lines.last_mut().unwrap().1 = l.items;
        } else {
            *next += 1;
        }
        Txn::NewOrder {
            w,
            d,
            c,
            o: *next + rollback as u64,
            lines,
        }
    };
    let run = |reference: &mut Vec<u64>, t: &Txn| {
        for (o, v) in execute(l, t, |o| reference[o as usize]).1 {
            reference[o as usize] = v;
        }
    };
    // Loading: stock 10 to 100, balances -10.00, then RING orders per district, 70% delivered.
    let mut reference = vec![0; l.history(cfg.common.request_num as u64) as usize];
    for w in 0..ws {
        for i in 0..l.items {
            reference[l.stock(w, i) as usize] = 10 + rng.gen_range(91);
        }
        for c in 0..DISTRICTS * l.customers {
            let row = add(
                1000 << C_YTD.0 | 1 << C_PAID.0,
                BAL.0,
                BAL.1,
                1000u64.wrapping_neg(),
            );
            reference[(l.customer(w, c / l.customers, c % l.customers) + C_ROW) as usize] = row;
        }
    }
    for k in 0..RING * DISTRICTS * ws {
        let c = rng.gen_range(l.customers);
        let t = new_order(&mut rng, k % ws, k / ws % DISTRICTS, c, false);
        run(&mut reference, &t);
    }
    for k in 0..RING * 7 / 10 * ws {
        run(
            &mut reference,
            &Txn::Delivery {
                w: k % ws,
                carrier: 1 + rng.gen_range(10),
            },
        );
    }
    let initial = &*Vec::leak(reference.clone());
    let (mut txns, mut h) = (Vec::with_capacity(cfg.common.request_num), 0);
    for _ in 0..cfg.common.request_num {
        let w = if rng.next_f64() * 100.0 < cfg.hot_pct {
            0
        } else {
            rng.gen_range(ws)
        };
        let (d, c) = (
            rng.gen_range(DISTRICTS),
            nurand(&mut rng, ac, l.customers, cc),
        );
        let mut u = rng.next_f64() * cfg.mix.iter().sum::<f64>();
        let kind = cfg.mix.iter().position(|p| {
            u -= p;
            u < 0.0
        });
        txns.push(if kind == Some(0) {
            let rollback = rng.next_f64() < 0.01;
            new_order(&mut rng, w, d, c, rollback)
        } else if kind == Some(1) {
            let (cw, cd) = if rng.next_f64() < 0.15 {
                (other(&mut rng, w), rng.gen_range(DISTRICTS))
            } else {
                (w, d)
            };
            h += 1;
            Txn::Payment {
                w,
                d,
                cw,
                cd,
                c,
                h: h - 1,
                amount: 100 + rng.gen_range(499_901),
            }
        } else if kind == Some(2) {
            Txn::OrderStatus { w, d, c }
        } else if kind == Some(3) {
            Txn::Delivery {
                w,
                carrier: 1 + rng.gen_range(10),
            }
        } else {
            Txn::StockLevel {
                w,
                d,
                threshold: 10 + rng.gen_range(11),
            }
        });
    }

    let mut footprints = Vec::with_capacity(txns.len());
    let mut outputs = Vec::with_capacity(txns.len());
    let (mut declared, mut touched) = (0, 0);
    let mut last = [vec![0; reference.len()], vec![0; reference.len()]];
    let mut path = [0; 2];
    for t in &txns {
        let f = footprint(l, t);
        let (out, writes, accessed) = trace(l, t, |o| reference[o as usize]);
        for o in &accessed {
            assert!(f.binary_search(o).is_ok(), "footprint misses object {o}");
        }
        // Rows are located only by order ids, customers, line counts and items, which
        // come from New-Order inputs, and by delivery cursors, which advance over them.
        // A sequencer replaying those columns therefore knows the accessed set.
        let f = if cfg.exact { accessed.clone() } else { f };
        for (k, s) in [&f, &accessed].into_iter().enumerate() {
            path[k] = path[k].max(depth(&mut last[k], s));
        }
        declared += f.len();
        touched += accessed.len();
        for (o, v) in writes {
            reference[o as usize] = v;
        }
        outputs.push(out);
        footprints.push(f);
    }

    let n = txns.len() as f64;
    Tpcc {
        requests: declare(footprints, reference.len()),
        txns,
        outputs,
        initial,
        reference,
        declared: declared as f64 / n,
        touched: touched as f64 / n,
        path,
    }
}

struct Config {
    common: Common,
    warehouses: u64,
    layout: Layout,
    /// Shares of New-Order, Payment, Order-Status, Delivery, Stock-Level.
    mix: [f64; 5],
    hot_pct: f64,
    /// Pessimistic tasks declare exactly the objects they access.
    exact: bool,
}

const HELP: &str = "TPC-C: pessimistic vs optimistic runtimes

  --warehouses <n>         Warehouses, 10 districts each    (default: --workers)
  --customers <n>          Customers per district           (default 100)
  --items <n>              Stock rows per warehouse         (default 1000)
  --mix <no,pay,os,dl,sl>  Transaction shares               (default 45,43,4,4,4)
  --hot-pct <n>            Share sent to warehouse 0      (default 0)
  --declare <inputs|exact> Pessimistic footprints           (default inputs)";

fn parse_config() -> Config {
    let mut c = Config {
        common: Common::new(50_000),
        warehouses: 0,
        layout: Layout {
            warehouses: 0,
            customers: 100,
            items: 1_000,
        },
        mix: [45.0, 43.0, 4.0, 4.0, 4.0],
        hot_pct: 0.0,
        exact: false,
    };
    c.common.parse(HELP, |flag, v| {
        match flag {
            "--warehouses" => c.warehouses = num(v, flag),
            "--customers" => c.layout.customers = num(v, flag),
            "--items" => c.layout.items = num(v, flag),
            "--mix" => c.mix = list(v, flag).try_into().unwrap_or_else(|_| die("--mix needs five shares")),
            "--hot-pct" => c.hot_pct = num(v, flag),
            "--declare" => {
                c.exact = match v {
                    "inputs" => false,
                    "exact" => true,
                    _ => die("--declare must be inputs or exact"),
                }
            }
            _ => return false,
        }
        true
    });
    if c.warehouses == 0 {
        c.warehouses = c.common.workers as u64;
    }
    c.layout.warehouses = c.warehouses;
    if c.warehouses > 0xfff {
        die("--warehouses must be <= 4095");
    }
    if !(0.0..=100.0).contains(&c.hot_pct) {
        die("--hot-pct must be in [0, 100]");
    }
    if !(1..=0xffff).contains(&c.layout.customers) || !(15..=0x1f_ffff).contains(&c.layout.items) {
        die("--customers must be in [1, 65535] and --items in [15, 2097151]");
    }
    if c.mix.iter().any(|p| *p < 0.0) || c.mix.iter().sum::<f64>() <= 0.0 {
        die("--mix shares must be >= 0 and not all 0");
    }
    c
}

fn main() {
    let cfg = parse_config();
    let (c, l) = (&cfg.common, cfg.layout);
    say!(
        c.csv,
        "=== TPC-C === workers={} requests={} warehouses={} customers={} items={} hot={}% work={}µs rounds={} seed={}",
        c.workers, c.request_num, cfg.warehouses, l.customers, l.items, cfg.hot_pct, c.work_us, c.rounds, c.seed
    );
    c.csv_header(
        "mix,warehouses,customers,items,declared,touched,par_declared,par_touched",
    );
    let mix = cfg.mix.map(|p| p.to_string()).join(":");
    let t = generate(&cfg);
    let par = t.path.map(|p| t.txns.len() as f64 / p as f64);
    say!(c.csv, "════ mix={mix} ════");
    say!(
        c.csv,
        "  objects/txn {:.1} declared, {:.1} touched; txns/critical path {:.1} declared, {:.1} touched",
        t.declared, t.touched, par[0], par[1]
    );
    let replay = Replay {
        txns: &t.txns,
        requests: &t.requests,
        outputs: &t.outputs,
        reference: &t.reference,
        initial: t.initial,
    };
    let columns = format!(
        "{mix},{},{},{},{:.1},{:.1},{:.1},{:.1}",
        cfg.warehouses, l.customers, l.items, t.declared, t.touched, par[0], par[1]
    );
    sweep(c, &replay, &columns, move |t, read| execute(l, t, read));
}
