import Rupti.Proofs.RuntimeOrder.Common

namespace Flow.RuntimeOrder

open Flow Flow.Runtime

/-- Fork-child guard in `stop_worker`: the `in_fork_child` call is
    block 3 and its true branch enters the fork-only region. -/
theorem stop_worker_fork_guard :
    blockMatches cupti_profiler_stop_worker 3 "rupti_cupti::ffi::in_fork_child" [4, 45]
      ["_14 = rupti_cupti::ffi::in_fork_child()"] ∧
    blockMatches cupti_profiler_stop_worker 4 "Switch" [5, 7]
      ["if move _14"] := by
  decide +kernel

/-- On the fork-child path the worker pin is cleared and the function
    returns without joining the inherited thread, closing the pin, or
    stopping the DMA stream: the path 5 → 6 → 33 → 44 touches none of
    `thread_join`, `dlclose_handle`, or `stop_stream`. -/
theorem stop_worker_fork_child_no_join_no_dlclose_no_stop_stream {trace k}
    (path : Walk cupti_profiler_stop_worker
      (branchTarget cupti_profiler_stop_worker 4 true) trace k) :
    ∀ b ∈ trace, (b.event != "rupti_cupti::ffi::thread_join" &&
      b.event != "rupti_cupti::ffi::dlclose_handle" &&
      b.event != "rupti_cupti::profiler::stop_stream") = true :=
  regionAll_walk [5, 6, 33, 44, 45] (by decide +kernel) path (by decide +kernel)

/-- The fork-child path clears `worker_pin` and marks the stream stopped
    without touching the worker handle. -/
theorem stop_worker_fork_child_clears_pin :
    blockMatches cupti_profiler_stop_worker 5 "core::ptr::null_mut" [6, 45]
      ["_15 = null_mut"] ∧
    blockMatches cupti_profiler_stop_worker 6 "Goto" [33]
      ["(*ctrl).worker_pin = move _15"] ∧
    blockMatches cupti_profiler_stop_worker 42 "Goto" [43]
      ["(*ctrl).stopped = const true"] := by
  decide +kernel

/-- The guard call (block 3) is the only predecessor of the fork
    branch Switch (block 4), so every walk from block 0 that reaches the
    branch has crossed the `in_fork_child` call. The `running = false`
    edge from block 2 bypasses the guard, so no such cut exists for the
    join, `dlclose_handle`, or `stop_stream` blocks themselves; those
    are excluded on the fork-child branch by the region proof above. -/
theorem stop_worker_branch_after_fork_guard :
    Requires cupti_profiler_stop_worker 4 "Switch"
      "rupti_cupti::ffi::in_fork_child" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45] (by decide +kernel) (by decide +kernel)

/-- After a successful join, `(*ctrl).worker` is cleared before any
    pin handling (blocks 34–41), so a retryable failure never leaves a
    stale thread id behind. -/
theorem stop_worker_clears_worker_after_join :
    blockMatches cupti_profiler_stop_worker 29 "rupti_cupti::ffi::thread_join" [30, 45]
      ["thread_join"] ∧
    blockMatches cupti_profiler_stop_worker 30 "Switch" [31, 34]
      ["if move _41"] ∧
    blockMatches cupti_profiler_stop_worker 34 "Switch" [40, 35]
      ["(*ctrl).worker = const 0usize", "if move _44"] := by
  decide +kernel

/-- Fork-child guard in `profiler_cleanup`: the true branch goes to
    block 2, which returns without `pc_sampling_cleanup` or slot teardown. -/
theorem profiler_cleanup_fork_guard :
    blockMatches cupti_profiler_profiler_cleanup 0 "rupti_cupti::ffi::in_fork_child" [1, 38]
      ["_1 = rupti_cupti::ffi::in_fork_child()"] ∧
    blockMatches cupti_profiler_profiler_cleanup 1 "Switch" [2, 3]
      ["if move _1"] := by
  decide +kernel

theorem profiler_cleanup_fork_child_returns_early {trace k}
    (path : Walk cupti_profiler_profiler_cleanup
      (branchTarget cupti_profiler_profiler_cleanup 1 true) trace k) :
    ∀ b ∈ trace, (b.event != "rupti_cupti::pc_sampling::pc_sampling_cleanup" &&
      b.event != "rupti_cupti::profiler::cleanup_pm_slot_locked" &&
      b.event != "rupti_cupti::profiler::finish_cleanup") = true :=
  regionAll_walk [2, 14] (by decide +kernel) path (by decide +kernel)

theorem profiler_cleanup_branch_after_fork_guard :
    Requires cupti_profiler_profiler_cleanup 1 "Switch"
      "rupti_cupti::ffi::in_fork_child" :=
  requires_of_cut _ _ _ _ [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38] (by decide +kernel) (by decide +kernel)

/-- Fork-child guard in `profiler_cleanup_locked`: the true branch
    returns from block 2 via block 13 without any slot cleanup. -/
theorem profiler_cleanup_locked_fork_guard :
    blockMatches cupti_profiler_profiler_cleanup_locked 0
      "rupti_cupti::ffi::in_fork_child" [1, 24]
      ["_1 = rupti_cupti::ffi::in_fork_child()"] ∧
    blockMatches cupti_profiler_profiler_cleanup_locked 1 "Switch" [2, 3]
      ["if move _1"] := by
  decide +kernel

theorem profiler_cleanup_locked_fork_child_returns_early {trace k}
    (path : Walk cupti_profiler_profiler_cleanup_locked
      (branchTarget cupti_profiler_profiler_cleanup_locked 1 true) trace k) :
    ∀ b ∈ trace, (b.event != "rupti_cupti::profiler::cleanup_pm_slot_locked" &&
      b.event != "rupti_cupti::profiler::finish_cleanup") = true :=
  regionAll_walk [2, 13] (by decide +kernel) path (by decide +kernel)

theorem profiler_cleanup_locked_branch_after_fork_guard :
    Requires cupti_profiler_profiler_cleanup_locked 1 "Switch"
      "rupti_cupti::ffi::in_fork_child" :=
  requires_of_cut _ _ _ _ [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24] (by decide +kernel) (by decide +kernel)

/-- Fork-child guard in `profiler_shutdown`: the true branch stores
    `false` into `PROFILER_INITIALIZED` and returns via block 14
    without visiting any slot. -/
theorem profiler_shutdown_fork_guard :
    blockMatches cupti_profiler_profiler_shutdown 0
      "rupti_cupti::ffi::in_fork_child" [1, 32]
      ["_1 = rupti_cupti::ffi::in_fork_child()"] ∧
    blockMatches cupti_profiler_profiler_shutdown 1 "Switch" [2, 4]
      ["if move _1"] := by
  decide +kernel

theorem profiler_shutdown_fork_child_returns_early {trace k}
    (path : Walk cupti_profiler_profiler_shutdown
      (branchTarget cupti_profiler_profiler_shutdown 1 true) trace k) :
    ∀ b ∈ trace, (b.event != "rupti_cupti::profiler::shutdown_pm_slot_locked") = true :=
  regionAll_walk [2, 3, 14, 32] (by decide +kernel) path (by decide +kernel)

theorem profiler_shutdown_branch_after_fork_guard :
    Requires cupti_profiler_profiler_shutdown 1 "Switch"
      "rupti_cupti::ffi::in_fork_child" :=
  requires_of_cut _ _ _ _ [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide +kernel) (by decide +kernel)

/-- Fork-child guard in `pc_sampling_cleanup`: the true branch returns
    from block 2 via block 11 without tearing down any session. -/
theorem pc_sampling_cleanup_fork_guard :
    blockMatches cupti_pc_sampling_pc_sampling_cleanup 0
      "rupti_cupti::ffi::in_fork_child" [1, 30]
      ["_1 = rupti_cupti::ffi::in_fork_child()"] ∧
    blockMatches cupti_pc_sampling_pc_sampling_cleanup 1 "Switch" [2, 3]
      ["if move _1"] := by
  decide +kernel

theorem pc_sampling_cleanup_fork_child_returns_early {trace k}
    (path : Walk cupti_pc_sampling_pc_sampling_cleanup
      (branchTarget cupti_pc_sampling_pc_sampling_cleanup 1 true) trace k) :
    ∀ b ∈ trace, (b.event != "rupti_cupti::pc_sampling::teardown_slot_locked") = true :=
  regionAll_walk [2, 11] (by decide +kernel) path (by decide +kernel)

theorem pc_sampling_cleanup_branch_after_fork_guard :
    Requires cupti_pc_sampling_pc_sampling_cleanup 1 "Switch"
      "rupti_cupti::ffi::in_fork_child" :=
  requires_of_cut _ _ _ _ [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30] (by decide +kernel) (by decide +kernel)

end Flow.RuntimeOrder
