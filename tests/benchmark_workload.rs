#[allow(dead_code)]
#[path = "../benches/support/workload.rs"]
mod workload;

#[test]
fn workload_order_is_reproducible() {
    let params = workload::WorkloadParams {
        obj_store_size: 100,
        request_num: 500,
        obj_per_req: 5,
        seed: 7,
    };
    let first = workload::generate_workload(workload::Dist::Uniform, &params);
    let second = workload::generate_workload(workload::Dist::Uniform, &params);
    assert_eq!(first.requests, second.requests);
    assert_eq!(first.touched_objs, second.touched_objs);
    let mut versions = std::collections::HashMap::new();
    for request in first.requests {
        assert_eq!(request.len(), 5);
        assert!(request.windows(2).all(|pair| pair[0].0 < pair[1].0));
        for (object, version) in request {
            let expected = versions.entry(object).or_insert(workload::INITIAL_VERSION);
            assert_eq!(version, *expected);
            *expected += 1;
        }
    }
}
