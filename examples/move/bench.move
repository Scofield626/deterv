module 0x42::bench {
    struct Counter has key { value: u64 }

    public entry fun create(account: signer, value: u64) {
        move_to(&account, Counter { value });
    }

    public entry fun increment(account: address) acquires Counter {
        let counter = borrow_global_mut<Counter>(account);
        counter.value = counter.value + 1;
    }

    public entry fun remove(account: address) acquires Counter {
        let Counter { value: _ } = move_from<Counter>(account);
    }

    public entry fun abort_after_write(account: address) acquires Counter {
        borrow_global_mut<Counter>(account).value = 99;
        abort 7
    }
}
