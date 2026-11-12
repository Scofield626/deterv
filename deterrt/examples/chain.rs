//! Runs one generic caller against `Local`, then against `Remote` with each worker in its own
//! process (`chain <id>` starts worker `id`).
use deterrt::{
    DeterRt, DeterTask, Error, Local, MemoryStore, ObjId, Placement, ProxyInfo, Remote, TaskView,
};
use serde::{Deserialize, Serialize};
use std::net::SocketAddr;
use std::process::Command;
use std::sync::Arc;

#[derive(Serialize, Deserialize)]
struct Add(i64);

impl DeterTask for Add {
    type Value = i64;
    type Output = i64;
    fn accesses(&self) -> &[ObjId] {
        &[1]
    }
    fn execute(&self, view: &TaskView<'_, i64>) -> (i64, Vec<(ObjId, i64)>) {
        let before = view.get(1).unwrap_or(0);
        (before, vec![(1, before + self.0)])
    }
}

async fn chain<R: DeterRt<Add>>(mut runtime: R) -> Result<Vec<i64>, Error> {
    let mut handles = Vec::new();
    for task in [Add(1), Add(2), Add(0)] {
        handles.push(runtime.dispatch(task)?);
    }
    let mut outputs = Vec::new();
    for handle in handles {
        outputs.push(runtime.join(handle).await?.output);
    }
    Ok(outputs)
}

fn workers() -> Vec<ProxyInfo> {
    let at = |port| SocketAddr::from(([127, 0, 0, 1], port));
    (0..2)
        .map(|id| ProxyInfo {
            listen_proxy_address: at(17000 + 2 * id),
            listen_primary_address: at(17001 + 2 * id),
        })
        .collect()
}

#[tokio::main]
async fn main() -> Result<(), Error> {
    let genesis = || Arc::new(MemoryStore::new([(1, 10)]));
    if let Some(id) = std::env::args().nth(1) {
        Remote::<_, Add>::serve(id.parse().unwrap(), genesis(), &workers());
        return std::future::pending().await;
    }
    let local = chain(Local::new(genesis())).await?;
    println!("local:  {local:?}");
    let exe = std::env::current_exe().unwrap();
    let spawn = |id: usize| Command::new(&exe).arg(id.to_string()).spawn().unwrap();
    let mut processes: Vec<_> = (0..workers().len()).map(spawn).collect();
    let remote = Remote::<MemoryStore<i64>, _>::new(&workers(), Placement::RoundRobin);
    let remote = chain(remote).await?;
    println!("remote: {remote:?}");
    for process in &mut processes {
        process.kill().unwrap();
    }
    assert_eq!(local, remote);
    Ok(())
}
