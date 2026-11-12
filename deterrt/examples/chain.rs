use deterrt::{DeterRt, DeterTask, Error, Local, MemoryStore, ObjId, Placement, Remote, TaskView};
use std::sync::Arc;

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

#[tokio::main(flavor = "current_thread")]
async fn main() -> Result<(), Error> {
    let genesis = || Arc::new(MemoryStore::new([(1, 10)]));
    println!("local:  {:?}", chain(Local::new(genesis())).await?);
    let remote = Remote::new(vec![genesis(), genesis()], Placement::RoundRobin);
    println!("remote: {:?}", chain(remote).await?);
    Ok(())
}
