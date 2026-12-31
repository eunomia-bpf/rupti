import Rupti.Proofs.RuntimeOrder.OperandBytes

namespace Flow.RuntimeOrder
open Flow Flow.Runtime

theorem activity_error_before_tls :
    let f := cupti_state_set_last_error
    blockMatches f 0 "rupti_cupti::state::in_fork_child" [1, 12]
      ["_2 = rupti_cupti::state::in_fork_child()"] ∧
    blockMatches f 1 "Switch" [2, 3]
      ["if move _2"] ∧
    blockMatches f 2 "Goto" [11]
      ["_0 = copy rc"] ∧
    blockMatches f 4 "rupti_cupti::state::last_error_slot" [5, 12]
      ["last_error_slot()"] ∧
    blockMatches f 11 "Return" []
      ["return;"] := by
  decide +kernel

theorem activity_child_skips_tls {trace k}
    (path : Walk cupti_state_set_last_error (branchTarget cupti_state_set_last_error 1 true) trace k) :
    ∀ b ∈ trace, b.event ≠ "rupti_cupti::state::last_error_slot" :=
  excludes_walk [2, 11] (by decide +kernel) path (by decide +kernel)

theorem activity_error_slot_unavailable :
    blockMatches cupti_state_set_last_error 5 "Switch" [6, 8] ["@discriminant(_5)"] ∧
    blockMatches cupti_state_set_last_error 8 "Goto" [10] ["goto bb10"] ∧
    blockMatches cupti_state_set_last_error 10 "Goto" [11] ["_0 = copy rc"] ∧
    blockMatches cupti_state_take_last_error 4 "Switch" [5, 7] ["@discriminant(_3)"] ∧
    blockMatches cupti_state_take_last_error 7 "Goto" [8] ["_0 = const 0i32"] ∧
    blockMatches cupti_state_take_last_error 8 "Return" [] ["return;"] := by
  decide +kernel

theorem activity_stack_unavailable :
    let push := cupti_state_rs_cupti_activity_push_ext_corr
    let pop := cupti_state_rs_cupti_activity_pop_ext_corr
    blockMatches push 8 "rupti_cupti::state::ext_stack" [9, 15] ["_7 = ext_stack()"] ∧
    blockMatches push 9 "Switch" [10, 13] ["@discriminant(_7)"] ∧
    blockMatches push 13 "Goto" [14] ["_0 = const 12i32"] ∧
    blockMatches push 14 "Return" [] ["return;"] ∧
    blockMatches pop 12 "rupti_cupti::state::ext_stack" [13, 28] ["_12 = ext_stack()"] ∧
    blockMatches pop 13 "Switch" [14, 23] ["@discriminant(_12)"] ∧
    blockMatches pop 23 "Goto" [27] ["_0 = const 12i32"] ∧
    blockMatches pop 27 "Return" [] ["return;"] := by
  decide +kernel

theorem activity_pair_lock :
    let f := cupti_state_acquire
    blockMatches f 0 "core::iter::traits::collect::into_iter" [1, 15]
      ["end: const 65536i32"] ∧
    blockMatches f 3 "Switch" [9, 4, 14]
      ["0isize: bb9, 1isize: bb4"] ∧
    blockMatches f 4 "core::sync::atomic::swap" [5, 15]
      ["_10 = &(*lock)", "_11 = core::sync::atomic::Ordering::Acquire", "_9 = core::sync::atomic::", "move _10, const true, move _11"] ∧
    blockMatches f 5 "Switch" [6, 12]
      ["if move _9"] ∧
    blockMatches f 9 "Goto" [13]
      ["_0 = const false"] ∧
    blockMatches f 12 "Goto" [13]
      ["_0 = const true"] := by
  decide +kernel

theorem activity_register_pair :
    let f := cupti_state_rs_cupti_activity_reg_callbacks
    blockMatches f 0 "rupti_cupti::fn_from_ptr" [1, 14]
      ["_7 = copy request_buffer; _6 = fn_from_ptr", "(move _7)"] ∧
    blockMatches f 1 "rupti_cupti::fn_from_ptr" [2, 14]
      ["_9 = copy complete_buffer; _8 = fn_from_ptr", "(move _9)"] ∧
    blockMatches f 2 "Switch" [3, 12]
      ["_5 = (move _6, move _8)", "@discriminant(_5._0)"] ∧
    blockMatches f 3 "Switch" [4, 12]
      ["@discriminant(_5._1)"] ∧
    blockMatches f 4 "rupti_cupti::state::begin" [5, 14]
      ["request = copy (_5._0 as variant Option::Some)._0; storage_live(complete); complete = copy (_5._1 as variant Option::Some)._0", "_12 = rupti_cupti::state::begin()"] ∧
    blockMatches f 5 "Switch" [6, 10]
      ["if move _12"] ∧
    blockMatches f 6 "rupti_cupti::state::publish_callbacks" [7, 14]
      ["_16 = copy request", "_17 = copy complete", "_15 = rupti_cupti::state::Callbacks { request: move _16, complete: move _17 }", "_14 = Option::Some { _0: move _15 }; storage_dead(_15); rc = publish_callbacks(move _14)"] := by
  decide +kernel

theorem activity_pair_store :
    let f := cupti_state_publish_callbacks
    blockMatches f 0 "rupti_cupti::state::acquire" [1, 7]
      ["&PAIR_BUSY", "_2 = acquire"] ∧
    blockMatches f 1 "Switch" [2, 5]
      ["if move _2"] ∧
    blockMatches f 2 "core::cell::get" [3, 7]
      ["_6 = copy pair", "&CALLBACKS", "_7 = core::cell::"] ∧
    blockMatches f 3 "core::sync::atomic::store" [4, 7]
      ["(*_7) = move _6", "_12 = &PAIR_BUSY; _11 = &(*_12)", "Ordering::Release", "move _11, const false, move _13"] ∧
    blockMatches f 5 "Goto" [6]
      ["_0 = const 12i32"] := by
  decide +kernel

theorem activity_pair_load :
    let f := cupti_state_callbacks
    blockMatches f 0 "rupti_cupti::state::acquire" [1, 7]
      ["&PAIR_BUSY", "_1 = acquire"] ∧
    blockMatches f 1 "Switch" [2, 5]
      ["if move _1"] ∧
    blockMatches f 2 "core::cell::get" [3, 7]
      ["&CALLBACKS", "_6 = core::cell::"] ∧
    blockMatches f 3 "core::sync::atomic::store" [4, 7]
      ["pair = copy (*_6)", "_11 = &PAIR_BUSY; _10 = &(*_11)", "Ordering::Release", "move _10, const false, move _12"] ∧
    blockMatches f 4 "Goto" [6]
      ["_13 = copy pair; _0 = Result::Ok { _0: move _13 }"] ∧
    blockMatches f 5 "Goto" [6]
      ["Result::Err { _0: const 12i32 }"] := by
  decide +kernel

theorem activity_allocation_pair :
    let f := cupti_buffers_refill_buffer
    blockMatches f 0 "rupti_cupti::buffers::deliver" [1, 40]
      ["_5 = copy buffer; _4 = deliver(move _5)"] ∧
    blockMatches f 1 "rupti_cupti::state::callbacks" [2, 40]
      ["_6 = callbacks()"] ∧
    blockMatches f 2 "Switch" [3, 9]
      ["@discriminant(_6)"] ∧
    blockMatches f 3 "Switch" [4, 9]
      ["@discriminant((_6 as variant Result::Ok)._0)"] ∧
    blockMatches f 4 "rupti_cupti::state::can_call" [5, 40]
      ["pair = copy ((_6 as variant Result::Ok)._0 as variant Option::Some)._0"] ∧
    blockMatches f 5 "Switch" [6, 8]
      ["if move _10"] ∧
    blockMatches f 6 "Indirect" [7, 40]
      ["_12 = copy pair.complete; _11 = Option::Some { _0: move _12 }; storage_dead(_12); (*buffer).done = move _11", "_14 = copy pair.request", "_15 = &raw mut (*buffer).data",
       "_16 = &raw mut (*buffer).alloc_size", "(move _14)(move _15, move _16, move _17)"] := by
  decide +kernel

theorem activity_zeroing :
    let f := cupti_buffers_refill_buffer
    blockMatches f 9 "rupti::ring::valid_span" [10, 40]
      ["supplied = copy (*buffer).alloc_size", "_23 = copy supplied"] ∧
    blockMatches f 19 "Goto" [20] ["_36 = copy cap", "(*buffer).window.capacity = move _36"] ∧
    blockMatches f 25 "core::sync::atomic::load" [26, 40] ["_44 = &ZEROED", "_42 = core::sync::atomic::"] ∧
    blockMatches f 26 "Switch" [27, 28] ["if move _42"] ∧
    blockMatches f 27 "Goto" [30] ["goto bb30"] ∧
    blockMatches f 28 "core::ptr::mut_ptr::write_bytes" [29, 40]
      ["_47 = copy data", "_48 = copy supplied", "move _47, const 0u8, move _48"] := by
  decide +kernel

theorem activity_completion_pair :
    let f := cupti_buffers_deliver
    blockMatches f 0 "core::ptr::mut_ptr::is_null" [1, 11]
      ["data = copy (*buffer).data", "done = copy (*buffer).done",
       "alloc_size = copy (*buffer).alloc_size", "used = copy (*buffer).window.used"] ∧
    blockMatches f 5 "Switch" [6, 9]
      ["@discriminant(done)"] ∧
    blockMatches f 6 "core::ptr::null_mut" [7, 11]
      ["cb = copy (done as variant Option::Some)._0", "_12 = copy cb"] ∧
    blockMatches f 7 "Indirect" [8, 11]
      ["_14 = copy data", "_15 = copy alloc_size", "_16 = copy used", "(move _12)(move _13, const 0u32, move _14, move _15, move _16)"] := by
  decide +kernel

theorem activity_delivery_uses_saved_callback :
    cupti_buffers_deliver.code.all (fun b => !containsOperand "&CALLBACKS" b &&
      b.event != "rupti_cupti::state::callbacks") = true := by
  literal_ops cupti_buffers_deliver
  decide +kernel

end Flow.RuntimeOrder
