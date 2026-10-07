use std::time::Duration;

/// Durations overlap and must not be added to estimate epoch latency.
#[derive(Debug, Default)]
pub struct EpochTimings {
    /// Sum of callback wall times across speculative and retry jobs, not CPU time.
    pub execution: Duration,
    /// Coordinator time waiting for speculative results; overlaps callback execution.
    pub barrier_wait: Duration,
    /// Time checking speculative read sets against earlier accepted writes.
    pub validation: Duration,
    /// Time awaiting retries, including scheduling and callback execution.
    pub retry: Duration,
    /// Time applying accepted writes and collecting results.
    pub commit: Duration,
}
