use deterrt::vdp::VersionedDependencyPassing;
use deterrt::{
    CommitStore, DeterRt, DeterTask, Error, Local, MemoryStore, ObjId, Planner, Remote, TaskView,
};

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

async fn chain<S: CommitStore<Value = i64>, D: VersionedDependencyPassing>(
    runtime: &DeterRt<S, D>,
    mut planner: Planner,
    workers: [usize; 3],
) -> Result<Vec<i64>, Error> {
    let jobs = [Add(1), Add(2), Add(0)]
        .into_iter()
        .zip(workers)
        .map(|(task, worker)| planner.register(task, worker))
        .collect::<Result<Vec<_>, _>>()?;
    // The last consumer may start waiting before either producer is dispatched.
    let handles = jobs
        .into_iter()
        .rev()
        .map(|job| runtime.dispatch(job))
        .collect::<Result<Vec<_>, _>>()?;
    let mut outputs = Vec::new();
    for handle in handles.into_iter().rev() {
        outputs.push(handle.join().await?.output);
    }
    Ok(outputs)
}

#[tokio::main(flavor = "current_thread")]
async fn main() -> Result<(), Error> {
    let (local, planner) = Local::new(MemoryStore::new([(1, 10)]), &[1])?;
    println!("local:  {:?}", chain(&local, planner, [0, 0, 0]).await?);

    let (remote, planner) = Remote::new(
        vec![MemoryStore::new([(1, 10)]), MemoryStore::new([])],
        &[(1, 0)],
    )?;
    println!("remote: {:?}", chain(&remote, planner, [0, 1, 0]).await?);
    Ok(())
}
