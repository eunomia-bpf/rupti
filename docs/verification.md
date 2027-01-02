# Verification scope

The proofs import [generated Rust definitions](../verification/Rupti/Extraction/Funs.lean).
The Rust functions execute in the Aeneas result and effect semantics. A total
postcondition requires a successful return. Panic and divergence do not satisfy
it. The extraction covers the safe core with the atomic storage module excluded
by `cfg(charon)`. Both builds call the same reservation, ordering, admission,
epoch and graph planning functions. The native adapter still issues the
atomic instructions. Extraction does not translate C, assembly or driver calls.

The build checks **3,327 theorems** across **32,207 audited declarations**.

- **Executable value semantics** cover **679/679 production functions**
  (**949/949** including 270 generated loop definitions and bodies). All 17
  modules under `src/core/` and the native atomic adapter forbid unsafe code.
- **Control-flow dominance** covers **2,975 distinct MIR bodies** and
  **39,735 blocks** across
  **48/48 production Rust files** under `src/` and `cupti/src/`, including all
  **8 files** in `src/ffi/`. [RuntimeOrder.lean](../verification/Rupti/RuntimeOrder.lean)
  and its [imported modules](../verification/Rupti/Proofs/RuntimeOrder) contain **1,304** kernel-checked `Requires` claims in **1,302** theorems.
  Two theorems each cover two device identity checks. These proofs establish
  call ordering at selected OS, FFI, ioctl, atomic, DMA and CUPTI boundaries
  on x86-64 Linux. Branch polarity outside explicit checks, AArch64-specific
  assembly, remaining FFI internals and the 218-line C shim stay in the
  trust boundary.

## CUPTI activity controls

[ActivityConfig](../verification/Rupti/Proofs/ActivityConfig.lean) proves
scope matching, latency bounds, launch flag encoding, signed priority
selection (including −3) and preservation of word 27. The
[record proofs](../verification/Rupti/Proofs/Records.lean) place the priority
bits in that word. Only Kernel11 transmits it.
The stream table proof checks driver queries (125 and 439) and runtime
queries (132 and 240). Like stream synchronization and stream waits,
they use slot 0. Event recording and graph launches use slot 1.
The latter covers driver CBIDs 514 and 515 and runtime CBIDs 311 and 312.
Event queries carry no stream argument.
[CuptiOps](../verification/Rupti/Proofs/CuptiOps.lean) covers supported
attribute widths and values, thread selection, the blocking-operation
predicate and the worker deadline. Its stream routing proof gives status
12 when a non-null context needs a default ID and the registry returns
zero. The per-thread route remains separate.

[Callback proofs](../verification/Rupti/Proofs/RuntimeOrder/ActivityCallbacks.lean)
check the child branch before TLS access, acquisition and release around
the pair snapshot, storage of the matching completion before the request,
and use of the saved completion. They check the missing-page paths,
the client zeroing flag and the allocation size passed to completion.
[Activity control flow](../verification/Rupti/Proofs/RuntimeOrder/ActivityConfig.lean)
checks the selected coordinates, forced bit, priority operands, successful
implicit sync branch, controller acquisition, join result and retry paths.
It checks the direct stream load, the stream saved in the API frame and
the branch that keeps synchronization calls from replacing a captured
graph leaf. Runtime graph launches enter the timing hook for 311 and
312. The depth checks skip nested timing and reserve completion for the
owning frame. The registry checks distinguish context and explicit stream
keys and verify that context destruction removes the context and default
stream IDs.

The graph proofs check the captured or fallback stream passed to selection
and emission, the cached row and delivery bits, and the wrapped bank
comparison before retirement. They check the false return on a failed
scoped copy, which keeps a dynamic bank pending for retry. For public
PTX, they check that the global copy failure passes the undelivered count
to the drop counter and that the row predicate excludes cleared kinds.
The [host tests](results.md#activity-delivery) exercise these paths on
both profiles.
[`Shadow.retireHead`](../verification/Rupti/Verification/Graph.lean)
proves that retiring a nonempty valid ring advances its head modulo 256,
decrements the pending count and preserves the loss count.
The control-flow proofs also check the saturating drop update and the operands of
the capture depth transition. The native atomic update retries on
contention and recomputes depth from the latest observed value.
[Finalization](../verification/Rupti/RuntimeOrder.lean) checks propagation
of the worker stop error. The [mutation tests](../verification/activity_mutations.py)
invert the join success test, acquire the controller with false, and
replace the selected stream with zero. All three fail kernel checking.

These checks constrain the extracted control flow and specific operands.
They assume native atomic and thread semantics, valid client allocations
and callback lifetimes, clock behavior and driver results. They do not
prove scheduler progress, every thread interleaving or hardware completion.

## Memory throughput

The [sampling proofs](../verification/Rupti/Proofs/Sampling.lean) cover
DRAM and LTS peak rates, counter selection and percentage arithmetic.
Both guards require a nonzero rate. For DRAM, `dram_window_representable_exact`
checks `peak × elapsed_ns ≤ (2³² − 1) × 32 × 10⁹`; the 32-byte sector
scale gives a 128 GiB wrap bound. For LTS, `lts_window_representable_exact`
proves the stricter test with `peak × 4 × elapsed_ns` on the left. Dividing
the fixed limit by four keeps the product within 128 bits for all 64-bit
inputs. `lts_window_representable_sound` proves that every count up to 400%
of sustained throughput fits in 32 bits in an accepted window. This guarantee
assumes bursts stay within 4× sustained throughput. Formula 31 uses the
sustained rate for normalization. Formulas 32–34 use the DRAM rate. Missing
peaks yield 0% for DMA and v1 images. Formulas 41
(`lts__t_sectors.sum.per_second`) and 56 (`lts__t_bytes.sum.per_second`)
share the nonzero LTS peak and wrap gate even on v1 images. Without that
bound, CUPTI returns 27 before copying any values. The 96-byte full snapshot
and 104-byte sample retain 32-bit counters, so DRAM wraps at 128 GiB.

For a window above its bound, `eval_metric_with_peaks` returns `(0, 1)`
for the affected throughput metrics. CUPTI checks the window before
evaluation and returns `CUPTI_ERROR_NOT_SUPPORTED` (27) without copying
any results. The general 64-bit percentage calculation still accepts
wide counts. Zero exposure gives zero. With positive exposure, the result
is 100% at or above peak. Below peak, it rounds down by less than 10⁻⁸
percentage points and stays strictly below 100%. The five-argument
evaluator supplies zero peaks.

The [device classification proof](../verification/Rupti/Proofs/Pma.lean)
excludes GA10B, GB20B and integrated devices from DDR clock conversion.
An unknown variant requires an explicit discrete CUDA attribute. The
control-flow proofs check that this decision precedes the memory clock
query and the OpenRM width check.

The [image proofs](../verification/Rupti/Proofs/CuptiOps.lean) pair the
32-byte v2 header with `IMAGE_SIGNATURE_V2` (`0x52555033`) and the 16-byte
v1 header with `PLAN_SIGNATURE` (`0x52555032`), also used for configuration.
A v2 prefix truncated to a v1 size cannot validate. Readers accept both
matching layouts and writers use v2. The proofs also cover sample offsets
and both directions of the index mapping. `profiler_data_size_spec` and
`profiler_sample_offset_in_spec` check target word size and the limit of
4,294,967,294 caller-owned intervals plus priming on 64-bit systems.
`profiler_configure_check_spec` separately bounds the worker ring at
65,536 cells. `host_pool_bounds` bounds a host index below 256 and its
offset by the GPU slot count below 272. Under a fresh serial and exclusive
claim, `host_claim_release` preserves uniqueness, excludes a second claim
and restores the prior pool on release. `host_disjoint` proves updates at
distinct indices commute. The MIR checks `host_reservation`,
`host_claim_before_success` and `host_release` cover the busy exchange,
object recheck and release stores. The availability-image read follows
pointer validation. `profiler_host_availability` checks that the host
stores the chip limit when no image is supplied. With an image,
`profiler_host_explicit_intersection` requires every path to publication
to pass through the bitwise intersection of the image and chip masks.
`profiler_host_integrated_excludes_dram` proves that intersecting any
supplied mask with `0xf7` clears the DRAM bit.
`profiler_host_plan_uses_availability` checks that AddMetrics and
GetConfigImage pass the stored mask to the feasibility check. A feasibility
check precedes the host plan update, configuration write and one-pass result.

For GetCounterDataSize, `profiler_size_availability` checks the dependency
subset test. `profiler_size_periodic_guard` and `profiler_size_dispatch`
check that an available request reaches the size write for borrowed readers,
zero dependencies or a feasible periodic route. An owned reader with
nonzero, unroutable dependencies returns 27. `profiler_size_failure_preserves_output`
excludes the size write after invalid sample counts, metric selection errors,
unavailable words and infeasible routes.

In [Sampling.lean](../verification/Rupti/Proofs/Sampling.lean),
`descriptor_slots` bounds each dependency mask to 20 bits.
`eval_formula_slots_sound` proves equality for samples agreeing on the
selected words with identical timing, partition count and peaks.
`avg_rate_per_second_spec` covers the full nanoseconds-by-partitions
product with a 128-bit denominator. Duration uses no counter words.
The MIR window checks cover both LTS percentage and sector rate (IDs 31
and 41), including rejection of unbounded polling intervals.
`formula_deterministic` proves that evaluation produces a unique
numerator and positive denominator for arbitrary sample and peak inputs.
The string catalog and C layout are checked separately by ABI tests.

The [stream proofs](../verification/Rupti/Proofs/CountersFfi.lean) show that
an LTS packet retains the maximum of the previous clock and the clock from
elapsed cycles and two trigger timestamps. `lts_clock_khz_wrap_guard_sound`
proves that rounding the clock up to whole kHz bounds the actual elapsed
cycles. Every accepted window satisfies
`4 × slices × sustained sectors per slice per cycle × cycles ≤ 2³² − 1`.
On GB110, 7,615,191 cycles in 4 ms round up to 1,903,798 kHz. At sustained
throughput alone, the 188 slices permit 4,294,967,724 sectors, so the
guard rejects this window.

The [control-flow proofs](../verification/Rupti/RuntimeOrder.lean)
check the bounded seqlock around peak publication, clearing and LTS updates.
`int rupti_pm_peaks(uint32_t ordinal, uint64_t out[3]);` returns DRAM
bytes/s, LTS sectors/s and a nonzero collector generation in that order.
The sequence number changes on publication, LTS update, entry into
teardown and clearing. Close publishes the negative owner PID before
teardown. The owner sees `-EBUSY` without output until the slot clears,
while a different process still sees `-ENODEV`. The collector generation
changes only on replacement and clears on close or detach. The proofs
place its publication and clearing between the odd and even sequence
increments. LTS updates preserve both the generation and the DRAM rate.
The reader checks for an even sequence and the current PID, reads all
three words, issues an acquire fence and rechecks the sequence. It
rejects generation zero before writing the output.
Four unsuccessful attempts return `-EBUSY`, which maps to status 13.

The generation combines an odd per-load seed in the high word with the
low 32 bits of an atomic fetch-and-add. The proofs check the seed
compare-and-exchange, use of the winning seed and the shift and mask.
A 64-bit calculation proves that bit 32 is set and the low word is
unchanged. The proofs trace both halves of the `PEAK_GEN_SEED` address
into the XOR with the shifted loader addition count. The address
distinguishes simultaneous mappings with the same count. The count
distinguishes reloads at the same address. If the count is unavailable,
monotonic nanoseconds replace it in the same calculation. The seed has
31 variable bits and the sequence wraps after 2³² attachments. The
nonzero guarantee does not imply global uniqueness.

`rupti_pm_auto_open_peaks` validates the output span before `access`.
On a live occupied slot, `rupti_pm_auto_open` returns 0 and
`rupti_pm_auto_open_peaks` returns `-EEXIST` without calling the opener,
publishing peaks or writing output. During teardown (`closing`), both
`rupti_pm_auto_open` and `rupti_pm_auto_open_peaks` return `-EBUSY`.
Only a successful new open with a nonzero generation reaches the
three-word write. The CUPTI reader installs close
callbacks only on success. Without `rupti_pm_peaks`, it skips the atomic
opener and tries the legacy callback. If an atomic provider reports success
with generation zero, it calls legacy close on the same ordinal when
available and returns `-ENODEV`. A generation-only provider requires
atomic open and a nonzero generation to close the collector. A competing open
returns 13 before the reader is copied out. Without a published handle,
Enable and GetCounterAvailability also return 13 for a closing collector.
Enable returns 12 when a handle is already published, even during pending
teardown. `profiler_published_availability` checks the identity query and
status dispatch before the profiler writes a cached mask.
The five generation-bound exports reject zero with `-EINVAL` before
entering their shared implementations. Drain validates the count and overflow outputs,
the snapshot span for a nonzero capacity and any non-null seventh
argument (`uint64_t *lts_peak_out`) before lock acquisition.
Inside `access`, the nonzero path loads the generation with acquire
ordering and compares it before invoking the operation. A mismatch
returns `-ENODEV` without dispatching the operation or writing outputs.
The original exports use zero internally to bypass the comparison.

Inside the generation guard, `auto_close_slot_ops` calls
`stream_stop_slot_ops` for every owned client. A stop or release failure
retains the slot for retry. `closing_rejects_io` proves that Start, drain
and snapshot reject the closing state with unchanged OS state. The FFI
returns `-EBUSY` for peaks and `-ENODEV` for supported counters while
keeping the generation for cleanup.
`client_release_resume` preserves the RM cursor on failure.
`release_stream_step` decreases it only on success. `release_suffix`
proves that responses to completed commands cannot affect a retry and
that the cursor cannot increase. `retry_power_only` reduces the last
retry to the power command. Only a completed release closes the
descriptors and removes the owned client. The idle drop proof requires
an empty mux journal. Only an empty slot after close reaches `clear_peaks`.

Enable saves the returned generation and DRAM rate before handle
publication. With a legacy open, Enable queries peaks separately. Only
a missing query symbol permits an unidentified session. A callback
returning `-ENOSYS` counts as an I/O error. Failed queries publish no
handle. Both Enable and GetCounterAvailability use `capture_owned_peaks`.
If a separate query reports absence or generation zero, the profiler
returns 27 without closing. Other query failures trigger one immediate
rollback close. Both paths
reset the control state and reader before returning the query status.
Even a busy rollback leaves no pending close. Without a saved identity
the profiler cannot safely retry it.

GetCounterAvailability captures the generation and DRAM rate before
writing the mask. A failed close after the write remains pending for
both identified readers and legacy readers without a query symbol.
Before retrying an unchecked close, the profiler rechecks any saved
identity. Confirmed loss clears local state without closing the replacement.
Other query errors retain the reader, device, identity and pending flag.
A close returning `-ENODEV` needs a second check confirming loss.
A matching identity maps the original error to 27. An inconclusive
check propagates its own status, including 13 for `-EBUSY`.

Start checks a retained identity or records a newly acquired one before
ring allocation and backend startup. Only a missing query symbol and
an unidentified reader together allow fallback. The DMA path maps the
batch before starting the stream. A null ring or batch mapping returns
status 8. The batch failure path reaches neither start nor stop. The
18-entry table used by `cuptiGetResultString` follows the zero-based
indices in `cupti_result_index_spec`. Slot and handle limits return
`CUPTI_ERROR_MAX_LIMIT_REACHED` (12) at index 3. Retryable contention
uses `CUPTI_ERROR_NOT_READY` (13) at index 13. Allocation failure uses
`CUPTI_ERROR_OUT_OF_MEMORY` (8) at index 17. The `modern_queries` test
checks the exact result strings for all 18 codes in both profiles.

A failed start unmaps the batch before mapping the exact
backend errno to a public status. `profiler_pm_status_spec` maps both
`-EBUSY` and `-EAGAIN` to 13. Start then releases the ring and preserves
the identity for retry.

The control-flow proofs check the four slot shifts and their union (1548).
With a saved generation, `profiler_drain_generation_callback` checks the
seven arguments shared by `rupti_pm_stream_drain_status_gen` and
`rupti_pm_stream_drain_gen`. Inside the locked operation,
`peaks_drain_locked_output_part1` ties the clock to the drained client.
`peaks_drain_locked_output_part2` checks the updated rate and output pointer.
`peaks_update_before_output` places publication before the optional
output write. `profiler_drain_generation_peak` checks that only a successful
round contributes to the session maximum. An empty confirmation read
also contributes, and a lower rate cannot erase a previously captured peak.

`profiler_pull_unchecked_requires_owner` checks that the absence of this
callback selects the ownership query for identified sessions, including
SM-only plans. The first read and every subsequent round pass the guard.
On the fallback path, `profiler_dma_ownership_status` checks that every
`checked_peaks` error reaches `profiler_pm_status` with the original errno.
The error branch returns that result without another read or a write
through a pointer. The pre-drain check, Stop and the post-drain refresh
map `-EACCES` to 35, `-EBUSY` and `-EAGAIN` to 13, and `-ENODEV` and
`-EIO` to 27. A failed check preserves earlier rounds and leaves the tail
unresolved. A failed hardware stop leaves the session running. After
hardware success the DMA branch discards the eager pull status and
returns zero. Decode reports outstanding errors before copying samples.

The pending-bit proof follows the extracted branches for all combinations
of the ownership guard, batch presence, overflow, stopped state and remaining data.
A fallback pull with a saved identity sets `peak_pending` after any nonempty round, even a single
priming snapshot. Overflow alone or an empty stopped read also sets the bit.
A live empty read without overflow leaves it unchanged. Decode confirms
ownership before exposing the latched overflow, including on retry.

The v2 header uses a 32-bit count and a 32-bit tag. The proofs check the
24-byte input to `fnv1a_bytes` and the nonzero 31-bit ID. Serial allocation
and the monotonic clock read both precede hashing. The timestamp helps distinguish
reloads that reuse the profiler table address and serial number.
Bit 31 marks borrowed polling.
Separate register and PTIMER reads can understate the counter interval
if the first timestamp is delayed. Borrowed sessions skip peak queries
and store zero rates. For IDs 31–34, 41 and 56 the flag sets the wrap risk before
the rate checks. The rejection path returns 27 without evaluating that
metric or copying any results. Legacy v1 readers supply a zero tag.

Decode handles a released ring as a no-op. For a nonempty image, a tag
or DRAM rate mismatch returns 1 before DMA drain, ring catch-up or sample
copy. The independent rate check also applies if two tags collide.

Stop and Decode record overflow, the hardware tail state and the need for
a fallback peak refresh even if a later read fails. Both skip the drain if a peak
was pending on entry. A pending batch or tail requires a refresh.
`profiler_stop_confirmation_before_pull` places the confirmed-sample check
before the Stop drain. `profiler_stop_confirmed_preserves_batch` rules
out a pull or a direct write to the pending bit on the confirmed branch.
Decode delivers confirmed intervals and overflow before reading the stopped tail.
The fallback path checks the generation and DRAM rate against Start before
taking the maximum LTS rate or clearing the bit. Either mismatch returns
27 from the refresh and preserves the prior maximum and pending bit.
Stop leaves this failure for Decode to report. Decode propagates the
status before ring catch-up, sample copying, completion, output writes
or ring release, preserving the overflow flag and read cursor.

`profiler_decode_dma_dispatch` checks all 16 combinations of DMA mode,
pending peaks, unread intervals and overflow. The buffer test includes
overflow even when the published and consumed counts match. After a read
error, `profiler_decode_confirmed_samples_part1` checks the pending and
overflow flags. With both flags clear, `profiler_decode_confirmed_samples_part2`
checks for unread intervals. Without a confirmed result,
Decode returns the error before completion.

For a retryable generation-bound empty overflow at Stop, Decode skips the drain,
passes the latched flag to ring catch-up and clears the latch. The output
path writes the resulting overflow flag. With room left and the tail
open, the reason is `OTHER` (0). A later Decode can retry the tail.
`profiler_decode_pending_refresh_before_overflow` places the fallback
refresh before the overflow write. A failed refresh preserves the outputs.

For borrowed polling, `profiler_worker_snapshot_status` checks status 13
before the permanent-error branch. The busy path sets `reprime` and the
success path clears it. Both return through deadline catch-up to the quit
check. Other errors latch the status and exit. The worker passes the flag
to `collect_sample`. After timestamp and warp validation, the re-prime
branch replaces the baseline and returns zero. The proof excludes both
delta computation and publication on every suffix from that branch.

Initialization, Start and ring release clear `reprime`. Stop checks the
flag after joining the worker and skips the final snapshot across a gap.
The busy edge of a final read preserves success. Other nonzero results
replace the return status. `profiler_decode_no_collect` excludes sampling
on every Decode path. If Stop finishes without an interval, Decode can
release the empty ring without attributing later GPU work to the session.

The [DMA limit proofs](../verification/Rupti/Proofs/CuptiOps.lean) bound
each read by 256 snapshots and the free cells in the ring. An unprimed
stream can read one extra snapshot because the first snapshot only sets
the baseline. For a ring within capacity, `profiler_dma_preserves_unread`
proves that the unread intervals plus the maximum new intervals still fit.
The control-flow proofs check the cursor load, the limit passed to the
reader, the capped publication loop and re-priming on hardware overflow.

`exec_stream_batch_ops_empty_noop` proves that an empty batch leaves
the state unchanged. For mux and unit writes, `exec_stream_batch_ops_status`
proves that the helper clears the reply count and preserves any nonzero
ioctl result as `(rc, true, true)`. The final flag marks uncertain completion.
It is clear exactly when the ioctl succeeds, the reply count matches and
the count is at most 124. In that case zero statuses yield `(0, false, false)`
and any register rejection yields `(-95, false, false)`. `exec_stream_batch_ops_count_mismatch`
and `exec_batch_ops_count_mismatch` prove that any smaller or larger count
after a successful ioctl returns `(-95, false, true)` for programming and `-5` for
strict batches. Both zero-reply lemmas specialize this result to nonempty
submissions. The MIR checks locate the saved count before the call and the
returned count before the reset.

[PmStream](../verification/Rupti/Proofs/PmStream.lean) proves that the
register validator accepts every broadcast and unicast mux write, every
metric write for a selected unit, and every periodic setup and stop write.
The proofs check alignment, four-byte bounds, nonzero masks and masked
values. The exclusive end is `0x2000000` on every chip.
`gb202_unique_sys` places SYS at `0x263000` and
`gb202_initial_matches_periodic` ties both initial SM bases to the
selected periodic banks. `probe_counter_offsets` proves that profile
words 4–7 recover the stop registers for bounded input bases.
The recording C backend checks +0x78 domain clock labels, both SM domains
on GB20B, all four domains elsewhere and four explicit register offsets. GB100/GB110 programs PCIe alone at `0x24c000`.
[Pma](../verification/Rupti/Proofs/Pma.lean)
checks the SM0 watchbus words `0x00171d1c` and `0x1b1a1918`.
`sm0_cpol_controls` checks controls `0x0c10003f` and `0x02080001` and
auxiliary words `0x08000000` and `0xff00`. `signals_exact`, `control_exact`
and `metric_value_exact` give the exact signal and control values.
`pmm_metric_program_write_spec` ties each accepted offset and value to
the register sequence. The proofs also check the L1TEX tail and both
five-input controls, the three datacenter stall controls, datacenter
SM control bit 31 and the GH100, GB100 and GB20B peripheral selectors.
`ada_periodic_signals` and `ada_mux` cover the AD102/AD103 issue, L1TEX,
Tensor, DRAM, LTS and PCIe signal words and peripheral muxes.
`tensor_mux` checks the Ada Tensor selector `0x0080ff80`.

`stream_capacity` bounds GH100 at nine physical selectors per bank,
GB100/GB110 at ten, GB202 at eight in the split stream layout and
GB20B and Ada at six. The extracted unit specification identifies each base
with its bank, GPC and selector or fixed peripheral address.
`pairwise_disjoint` separates the full 0x130-byte windows of distinct
locations within these bounds, including SM versus peripheral units.
`selected_slots_disjoint` proves the same separation for any two
different successfully routed slots. The selector loop counts enabled
bits in earlier GPCs and in the current GPC to recover the logical group,
including when the physical mask has holes.
`topology_rejects_overlapping_groups` carries failed stream bounds
into the topology check. `invalid_topology_no_io` proves that programming
and both credit paths return `-22` with unchanged OS state.
`set_stream_credits_ops_bounded` follows the extracted stream allocation
through budget discovery, wire construction and validation to the
`rm_cmd_credits` call, including ioctl failure. `submitted_bound` proves
that every entry is positive and within its router limit. The request
has exactly `n + 2` entries, including FBP and SYS. `request_layout`
proves from the extracted serialization loop that column 0 of every
entry contains `kind | (index << 8)` for the router at that position.
The sum of the allocations fits the total returned by `rm_total_credits`.
If that query is unsupported, the collector requires a complete mapping
and uses the 32-bit maximum.

`stream_budget_origin` links the actual pool reply, `stream_mapping`,
`rm_credit_mapping` and `stream_limits` in OS call order. For each pool
row, `submitted_pools` sums column 1 of the submitted entries at the
indices in `poolIndices`. The query construction proof checks kind and
index in every outgoing row. `routerIdentity` ties both fields of each
accepted reply row to the same router as the submitted word. A GPC-only
query has `n` rows. A complete mapping also covers FBP and SYS.
A successful mapping selects exactly the reply
rows whose columns 0 and 2 match the pool kind and ID. `counted_members`
proves that the extracted loop counts this same set. Without mapping
support, each pool is charged for every router of its kind. The pool
scan bounds the share by the smallest matching capacity. The sum fits
each returned pool's own total in either case, including when the final
submission fails. If pool discovery itself is unsupported there are no
reported pool bounds and the aggregate limit still applies.

`mux_slots_exact` and `pmm_tpc_mux_slot_mask_exact` give the dependent
slots for each broadcast write and logical TPC group.
`program_stream_muxes_ops_exact` begins with chip-specific routes.
`mux_skip_disabled` skips disabled groups and `mux_journal` records
confirmed or uncertain writes. The first read saves the original
word before a write. Failed reads skip the write and repeated programming
preserves the saved word. Cleanup writes the saved bits under the
original mask. `mux_restore_mask` proves that the masked write restores
the original bits and preserves all bits outside the mask.
`mux_op_no_sm_broadcast` excludes the `0x424304` alias in both branches
of the periodic mux selector on all seven chips. On AD102 and AD103 it
also excludes `0x419b04`. Each SM selector has its own physical TPC
address and saved word.
A rejection removes the dependent routes.
`program_mux_exact`, `program_stream_muxes_ops_dirty_exact` and
`clear_muxes_ops_exact` preserve equality of the dirty count and the
number of pending entries, including repeated writes and failed restores.
`mux_clear_reverse` decrements the index before cleanup, clears a bit
only on success and retains both failed bits and the first error.
`stream_start_slot_ops_rollback` preserves the original start error
when cleanup runs. `cleanup_idle_muxes_retains_pending` saves the
remaining obligations, and `auto_close_slot_ops_retains_on_failure`
passes through the failed stop result without dropping the slot.
`counter_periodic_muxes_before_units` checks call order in MIR.
`program_stream_units_ops_subset` proves by induction that the returned
armed mask is a subset of the mux mask for every successful loop return.

`journal_capacity` bounds the active geometry at 192 TPCs, with room
for two banks per TPC and three peripheral banks. `ranked_bank` connects
a returned TPC to its active rank. `ranked_windows_disjoint` separates
the 0x130-byte windows for distinct ranks. `pairwise_disjoint` also
covers distinct banks at one rank and the three peripheral locations.
These statements concern the address formulas in the implementation.
They cannot establish physical routing on new hardware.

`program_stream_unit_checked` covers a selected slot with space in
the 387-entry journal. It proves that the programming batch retains
mode 0 (ALL_OR_NONE) and that the strict execution result controls the
update. Success appends the base, increments the count and sets the slot
bit. An uncertain failure appends the base for cleanup and increments the
count without setting the bit. A confirmed rejection preserves the array,
count and mask. `program_rank_ops_exact` relates one rank to the inner
loop with the previous journal length. `program_rank_ops_subset` and
`program_stream_units_ops_subset` bound the confirmed bits at both levels.
For an explicit plan with dense active ranks, descriptors that fit the
journal and successful RM replies, `program_stream_units_ops_complete`
proves equality with the requested mux mask. The journal prefix equals
the ordered list of selected bases, including peripherals at rank zero
and each selected SM bank at every active rank.

`feasible_mux_coverage` starts with a periodic mask feasible on the physical
routes and a clean `program_stream_muxes_ops` run from error sequence zero.
It derives a nonempty mux mask covering every required slot.
`periodic_programming_complete` composes this result with the rank proof
under the same topology, journal and successful unit reply assumptions.
It proves a positive bank count and exact equality of the journal prefix
with the full ordered bank list. A failed rank can remove
a bit from the device-wide intersection even when a prior rank succeeded.

`pmm_armed_counter_mask_exact` maps the unit mask to the 20 counter slots.
The empty mask yields zero and `0x1fff` yields `0x66ff`.
Slot 10 supplies total LTS sectors and slot 12 supplies PCIe alone.
Slot 11 is unused. L2 hit rate, NVLink and stall percentages remain
outside the periodic mask pending [#86](https://github.com/eunomia-bpf/rupti/issues/86).
`supported_exact` fixes the periodic masks by variant.
`chip_supported_mask_exact` gives zero for index 0 (GA100) and out-of-range
indices, `0x66ff` for indices 1–7 (AD102, AD103, GH100, GB100, GB110,
GB203, GB202) and `0xf7` for indices 8–9 (GB20B, GB10). The discovery test
checks this name order. `profiler_chip_compatibility_alias` checks the
MIR branch that maps the historical `GB103` spelling to `GB203` before
lookup. The index proof concerns planning masks only.
`periodic_mask_feasible_coverage` requires all requested slots to be available
and covered by one set of routes. The host plan checks, owned SetConfig
and owned sizing with nonzero dependencies apply this condition.
Duration sizing needs only timestamps.
`one_tpc_mask` removes bits 1 and 7 without a second TPC.
`periodic_metric_slot_masks` maps metric 5 to slot mask 18 (bits 1 and
4): the periodic image programs the slot 0 + slot 3 combination in a
single pass, so metric 5 needs no second elapsed word. Bit 5 in the
raw mask denotes issued instructions.
`sparse_peripherals` checks the availability mask. The owned collector
queries OpenRM `FB_GET_INFO_V2` indices `0x19` (FBP count), `0x1a` (FBP mask), `4` (FBPA)
and `0x22` (LTC). Only count 1 and mask 1 establish the supported
FBP0 layout. A failed query counts as zero. DRAM requires active FBP
and FBPA units on a discrete GPU. LTS requires active FBP and LTC units.
The public `rupti_topology` layout carries only GPC/TPC geometry for routing.
The low-level `rupti_pm_program` uses the chip profile for peripheral
presence. No separate PCIe PMM presence bit is exposed by the queried
OpenRM controls. The owned path assumes PCIe on supported discrete
chips, excludes integrated devices via CUDA attribute 18 and uses the
chip classification when that attribute is unavailable. GB20B is integrated.
Setup intersects the armed and supported masks. `stream_start_slot_ops_unsupported` proves
that an unsupported generation-checked request returns `-95` before
a retained cleanup can write registers. Legacy start supplies zero.
`pmm_unit_counter_mask_exact` identifies the inputs for each slot.
`record_stream_error_exact`
checks the per-slot updates after failed mux or unit writes. Each failure
increments one shared sequence number before updating its dependent slots.
Missing TPCs leave the array unchanged. `pmm_programming_error_exact`
folds over the 13 slots, skipping armed units and failures unrelated to
missing counters. `pmm_failure_rank_exact` ranks retryable ioctls above
other ioctl errors, then register rejection, then no failure.
`pmm_prefer_failure_earlier` breaks positive-rank ties by occurrence.
`pmm_dram_mux_before_sm_unit` selects an earlier DRAM mux error of `-13`
over a later SM error of `-5` for a combined plan and selects `-5` for
SM alone. `pmm_unsupported_ioctl_vs_rejection` distinguishes a genuine
ioctl `-95` from register rejection when no units arm. Only the latter
falls back to `-5`. With other units armed, `pmm_dram_ioctl_and_rejection`
preserves ioctl `-5` and maps register rejection to `-95`.

`prepare_periodic_setup_ops_missing_required` proves that a nonempty set
missing a required counter attempts to disarm the recorded bases and
returns the selected error, defaulting to `-95`, without triggering.
The returned count is zero on successful disarm and the full armed
count on failure. `periodic_activation_all_or_none` proves that the
activation loop preserves mode 0. The MIR proofs distinguish the mode-1
pre-arm batch from the fresh mode-0 batch passed to the strict trigger
call. Auto-open leaves periodic triggers disabled. On Hopper and Blackwell both enable writes share one all-or-none
request. Atomic rejection depends on OpenRM enforcing that mode.
`activate_periodic_stream_ops_trigger_failure` distinguishes a failure building
the trigger batch from a failure after submission. Before submission,
`disarm_stream_units_ops_strict` covers the unit-only rollback. After
submission, even an error can mean the trigger writes reached the device.
`disarm_periodic_ops_strict` links trigger shutdown to the first strict
mode-0 batch. `disarm_batch_terminal` stops on an error or a final batch.
`disarm_batch_continue` reduces the remaining count by 61 after success.
`disarm_pass_bound` gives at most seven batches of at most 124 writes,
including both trigger writes in the first batch. Setup preserves the activation error and returns
zero armed bases and a clear `trigger_dirty` on successful rollback. On
failure it returns the original armed count and sets `trigger_dirty`.
Either rollback outcome leaves `backlog_dirty` set after failed submission.
A failure building the batch preserves the existing backlog flag. The MIR checks trace the
shutdown call, retained count and both flags in the returned tuple.

`drain_client_ops_dirty_busy` proves that either dirty flag on a mapped
channel returns `-16` before cursor access, leaving state and output intact.
After disarm, `start_attempt_ops_always_reconciles_before_setup`
covers both values of `backlog_dirty`. A failed discard returns its error
and state without setup. On success, `discard_stream_backlog_ops_success`
identifies the two hardware reads and the acknowledgement of
`available & !31` bytes between them when that amount is positive.
The confirming read must report zero bytes, no overflow and exactly
the same aligned `put`. A consume advances only `get`.
`discard_stream_backlog_ops_aligned_skew` rejects two empty reads
at 64 then 0 with `-11`. Clean confirmation reconciles `get = put % buf_size`.
A cursor change sets the backlog flag even without a consume.
`discard_stream_backlog_ops_idle` proves that an unchanged idle cursor
preserves the entire client. `discard_stream_backlog_ops_monotone`
keeps a dirty channel dirty on every return. The MIR checks exclude
resets of the session counters, timestamps and loss flags during discard.

`discard_stream_backlog_ops_query_failure` and
`discard_stream_backlog_ops_confirm` cover errors on the first and
second queries. Both set `backlog_dirty`, even when no data was visible.
`discard_stream_backlog_ops_marks_dirty_on_ack_or_overflow` covers
failed reconciliation after an acknowledgement attempt or overflow.
`discard_stream_backlog_ops_preserves_gen_owned` preserves ownership,
the LTS clock and the session timestamp floor on every return.

`prepare_periodic_setup_ops_ready` covers setup, muxes and units.
`activate_periodic_stream_ops_success` requires another discard after
setup and a successful GPU PTIMER sample before trigger submission.
`activate_periodic_stream_ops_abort` covers a failed discard or sample.
The collector attempts unit rollback, keeps the armed count if that
fails and returns the original error. The MIR proofs exclude trigger
submission on both paths and check the FFI clock hook. Equal CPU
endpoints give the RM sampler a valid zero-width bracket. Start uses
only the device timestamp.

`start_attempt_ops_session_clock` ties a successful Start to the
sampled floor and a cleared LTS clock. `start_attempt_ops_failure_clocks`
preserves both prior values on errors. The FFI updates the published LTS
peak only on success. With a clean, unchanged cursor, an empty drain
after failed setup or sampling reads the previous peak.
`start_attempt_ops_dirty_until_success` proves that a previously dirty
channel clears its backlog flag exactly when Start returns zero. This
covers both discards and failures during setup, sampling or activation.

`drain_span_ops_drop_packet` proves that skipping a trigger below the
floor or an orphan counter advances one packet without changing the
accumulator or output. An orphan has no pending trigger and `cur_ts = 0`,
as at session start or just after overflow recovery.
`consume_tag_exact` proves that each of the seven periodic tags consumes
only its own packet budget and rejects an exhausted budget.
`complete_tick_exact` requires zero remaining packets for every tag.
`wrong_sequence` rejects a foreign trigger sequence. `tick_sum_exact`
checks additions and `partition_sum` proves exact totals on a successful
accumulation. `tick_accounting` and `complete_tick_iff_counts` relate
accepted packet histories to the original budgets. Each selected SM tag
needs exactly one packet per TPC and each selected peripheral tag needs
one. Requested words equal the natural-number sums of their deltas.
Unrequested words contribute zero to the checked tick.
`selected_overflow_iff` characterizes failure of the addition loop and
`elapsed_only_fits` specializes it to mask `0x10`, independent of the
active-warp total. Diagnostic mode checks every word.
`fbp_directional_packet` permits independent directions without requiring
the combined total to fit. `drain_span_ops_first_trigger` resets per-tick state,
preserves all 20 cumulative words and copies the last trigger time into `prev_ts`,
even after a stopped flush. Start and overflow recovery clear both
timestamps, preventing an LTS measurement across a session boundary
or gap. This boundary relies on the
sampler and PMA timestamps sharing a monotonic GPU PTIMER in nanoseconds,
without reset or wrap across the restart. Old triggers in flight at
activation must have timestamps strictly below the sample. Equality is
accepted. DMA must deliver their untagged counter data before the first
accepted trigger. The host tests simulate these conditions and the
proofs take packet contents and clock readings as inputs.

`start_attempt_ops_late_stopped_packets` starts from a clean stopped
channel with no pending tail. When the first read reports whole packets,
checked Start acknowledges them and confirms the cursor before setup.
If discard fails after that read,
the collector stays stopped with no armed units and Drain returns `-16`
without changing the output.

`start_attempt_ops_active_busy` proves that a valid restart returns
`-16` with the entire slot and OS state unchanged when streaming or
when a stopped tail remains pending. The MIR guard precedes disarm and
accumulator reset. A failed rollback leaves the client stopped with its
armed bases recorded. `client_stop_periodic_ops_retained` covers the
unit-only retry. `client_stop_periodic_ops_dirty` proves that Stop retries
the combined shutdown even with streaming off and clears the count and
flag only on success. `start_attempt_ops_dirty_retry` shows that a
failed retry returns its error with the slot intact. A successful retry
continues from the cleared state. The MIR checks rule out programming on
the error branch. Close checks for a running stream or retained bases
before releasing the slot.

`prepare_periodic_setup_ops_no_armed_units` proves that a zero confirmed
unit mask triggers rollback even when the required mask is zero. Setup
keeps the selected error (default `-5`) and retains all recorded bases
if disarm fails. With no bases, disarm issues no ioctl. The MIR proof
follows the zero-mask path through disarm and return without activation.

`counter_rm_default_page_size` checks the low allocation word `0x2a000000`
combined with `attr2` in the upper half. The MIR proofs also check
that `rm_alloc_mem` retries the 128-byte `NV01_MEMORY_SYSTEM` request
only on status `0x40` or `0x3a` with a recognized kernel driver branch
below 545. `counter_rm_prefix_requires_old_branch` checks that the
branch test precedes the retry. Both calls use 16-word arrays.
`counter_rm_alloc_storage` bounds the two wire lengths and a full
128-byte class read. The 120-byte retry covers pre-545 length checks.
Only success replaces the original status. The default page attribute
addresses the R535 page-size rejection directly.

For an active programmed stream, `client_stop_periodic_ops_checked`
covers 0 through 387 armed banks with addressable offsets, supported
trigger writes and returning RM calls. `disarm_batches_checked` inducts
over the remaining banks. `disarm_stream_units_ops_checked` covers
unit-only cleanup, including no work at count zero. `disarm_periodic_ops_checked`
includes the trigger writes in the first batch. `shutdown_bound` gives
at most seven strict batches of at most 124 operations each. On success,
each armed index receives zero writes at offsets `+0x9c` and `+0x108`
and Stop clears the count. A failed batch preserves the entire client,
even if earlier batches succeeded. `shutdown_retry` shows that any finite
sequence of failures leaves the same journal for a complete retry with
clean replies. This assumes hardware honors strict batches and repeated
zero writes are idempotent. Persistent driver failure can prevent progress.

The FFI passes `expected_gen != 0` to start, stop and drain under the
slot lock. A successful `rupti_pm_stream_start_gen` pins those controls to
matching `_gen` calls until `auto_close` or `auto_close_gen` destroys the
collector. The three `_unchecked_busy` proofs establish `-EBUSY` with
unchanged OS and slot state. Drain also preserves the output slice and
returns `(-16, 0, false)`. The MIR proofs place each guard before
hardware access and show that the only direct ownership write sets
`gen_owned` to true.

`start_attempt_ops_monotone` proves that the new ownership bit is
true exactly when the old bit was true or the checked start succeeded.
`checked_start_excludes_unchecked_controls` applies all three guards to
the live slot returned by that start. The stop and drain proofs preserve
the bit exactly, including errors, empty confirmation and terminal
overflow. A terminal gap can leave `backlog_dirty` for a checked restart.
`checked_empty_then_late_packet_excludes_unchecked` composes a successful
checked start, stop, empty read and late one-snapshot read. The first
start establishes ownership, so the final unchecked drain fails at any
capacity even if the stopped tail had previously cleared.

`cursor_matches_get_spec` proves the ring equation on natural numbers
using the extracted 128-bit addition and remainders. Sizes below 32
always fail. Outside overflow recovery, a stopped read requires
`(get + available) % buf_size == put % buf_size`, even for zero bytes.
`drain_client_ops_stopped_cursor_mismatch` returns `(-11, 0, false)`
and sets `tail_pending`. `confirm_stopped_ops_cursor_mismatch` returns
`(-11, 0)` with the client unchanged. The caller retains the pending
snapshot and re-arms the tail. MIR checks place the comparison before
the stopped decode and before successful confirmation.

`drain_client_ops_stopped_partial_tail_eagain` proves that a successful
cursor query on a stopped, mapped channel with no current or prior gap and a partial
32-byte packet returns `(-11, 0, false)`. The result sets
`tail_pending` and preserves the rest of the active state, the output
slice and the OS state immediately after the query. The MIR path skips packet reads
and acknowledgements. CUPTI retains `dma_more` and the ring. Decode delivers
confirmed intervals first with `OTHER` when space remains, then returns
13 on a persistent partial packet. Restart stays blocked.

`drain_span_preserves_tail` proves that a span starting at offset zero
consumes a multiple of 32 bytes within its length. It preserves the output
capacity, streaming and tail flags and keeps a pending interval open.
`drain_decode_ack_ops_commit` covers contiguous and wrapping reads.
Each decoded span updates a staged accumulator. An accepted consume commits
its cursor and emitted count together. Rejection preserves the previous
cursor, counters and count. Either reply can latch overflow. The output
beyond the committed count can contain scratch snapshots. Replay assumes the driver leaves the cursor unchanged
on a rejected consume. `drain_client_ops_ack_failure` covers the first pass.

After a stopped flush, `has_pending = false` and a nonzero `cur_ts`
identify a published trigger. For a counter at the start of the next
span, `drain_span_ops_delayed_counter` proves that decoding consumes
exactly 32 bytes, latches overflow and stops. The MIR theorem
`counter_drain_overflow_skips_wrap` excludes a second span on this path.
`drain_batches_ops_delayed_counter` proves that successful acknowledgement
commits the cursor, keeps the stopped tail pending and returns the prior
prefix or `-11` if empty. `drain_client_ops_delayed_counter_recovery`
connects two reads. The first returns `(-11, 0, false)` and preserves
`overflow_seen`. With a synchronized cursor and successful discard, the
next returns `(0, 0, true)` and clears both timestamps and all 20 words.

`drain_client_ops_failed_query` and `drain_passes_ops_post_ack` latch
overflow even when a query returns an error. `drain_batches_ops_ack_overflow`
ends a pass immediately on a successful consume reporting overflow.
It returns the committed prefix or `-11` if empty and re-arms a stopped
tail. `counter_ack_overflow_no_confirm_or_flush` excludes both confirmation
and the tail flush on that path. The next drain handles the latched loss.

`drain_client_ops_stopped_passes` reduces the aligned, consistent stopped path to
the pass wrapper and its extracted batch loop. `drain_passes_ops_early_return` covers an error, live
stream, full output or incomplete consume. `drain_passes_ops_post_ack`
checks an arbitrary complete stopped pass with room left. A fresh query
requests an updated cursor and waits for it. A failed query, overflow,
cursor mismatch, partial packet or data still present after 16 passes preserves the pending
interval. Overflow also sets `overflow_pending`. The call returns the
committed prefix if nonempty and the error otherwise. Success continues
with the fresh byte count. Only a clean zero count admits the stopped
flush. `flush_stopped_tail_ops_pending` checks the final snapshot at the
end of the committed prefix. `flush_stopped_tail_ops_exact` proves that
the tail stays pending if the public count is nonzero or a snapshot remains.
`drain_batches_tail` and `drain_passes_ops_retry` cover either incoming
value of `tail_pending`. A failed acknowledgement or confirmation,
exhausted output, or incomplete consume re-arms a stopped stream.
`drain_client_ops_nonempty_blocks_start` proves that a valid restart
returns `-EBUSY` with the slot unchanged after a nonempty stopped read,
a first overflow already latched on entry, or a hardware read that fails
or leaves a snapshot pending.
`drain_client_ops_zero_capacity` covers both live and stopped reads,
including repeated overflow. `drain_client_ops_confirmed_empty` proves
that a clean `(0, 0, false)` read with output capacity clears the tail
when no snapshot remains. The MIR checks cover the capacity test,
the nonzero count branch and the guard writes on the early exits.
The direct collector test
`auto_open_and_synthetic_pma_dma_packets` observes a late overflow
after the final snapshot is flushed and before the next Start.
The MIR proofs require confirmation on every path from a decoded pass
to the flush and exclude the flush on failure.

`drain_client_ops_overflow_ack_failure_latches_pending` proves that a
rejected overflow discard sets `overflow_pending` and re-arms a stopped
tail without advancing the cursor.
`drain_client_ops_overflow_exact` covers a hardware overflow, a latched
failure or a stopped `gap_remnant` after the hardware flag clears.
`drain_overflow_ops_exact` acknowledges only `available & !31` and sets
`get = (put - (available & 31)) % buf_size` with wrapping subtraction.
Recovery clears the partial interval and both trigger timestamps, retains the
LTS clock and timestamp floor and returns `(0, 0, true)`. A fresh overflow
on the discard reply stays pending unless this read terminates the stopped
tail and sets `backlog_dirty`. The first stopped hardware loss sets
`overflow_seen` and `tail_pending`. A second loss with output capacity
clears both flags and sets `backlog_dirty` so Start must reconcile any incomplete bytes before setup.

`drain_overflow_ops_skew` checks the wrapping subtraction before any
acknowledgement. Misalignment returns `-71`. A hardware overflow sets
`overflow_pending`. With the flag clear the latch stays unchanged.
An already guarded stopped client retains its entire state.
`drain_client_ops_skew_then_packets` derives the clear latch from the
first discard and composes two public reads. After a skewed remnant, a
successful decode and acknowledgement followed by an empty cursor
query append the last snapshot to the decoded prefix. The returned
count includes that snapshot and the tail stays pending. The MIR checks exclude
latch writes on the flag-cleared skew path.
`drain_overflow_ops_aligned` proves that reducing
the aligned cursor modulo a buffer size divisible by 32 preserves alignment.
`drain_decode_ack_ops_aligned` proves that both spans fit in the cursor
report, so the byte sum cannot saturate. It uses `packet_cursor_advance_aligned`
for wrapping addition and shows that the retry bit survives the entire pass.
`discard_stream_backlog_ops_aligned` covers restart cleanup, including every
failure path.
`gap_remnant_excludes_packets` and the MIR branch checks exclude complete
packets and unmarked suffixes from remnant recovery.
`drain_client_ops_complete_packets_after_gap` sends complete packets to
the decoder even when the same cursor includes a new partial suffix.
A live discard records a partial suffix across Stop.
`live_remnant_stopped_termination` composes
the loss transitions when that suffix persists for two stopped reads.
The second clears both retry and remnant flags and marks the backlog dirty.

`stopped_incomplete_tick_gap` covers a final incomplete trigger at a
confirmed empty cursor. With output capacity the pass reports
`(0, 0, true)` immediately and clears `has_pending`, `overflow_pending`
and `tail_pending`. Earlier committed snapshots take priority.
`stopped_gap_status` preserves status 1 on the original drain and gives
status 2 on the detailed drain when the stopped restart guard clears.
`pm_stopped_gap_status_under_lock` checks the status inputs in the slot
callback. `terminal_gap_after_publication` places the status test at the
exit of the capped snapshot loop, before the short-read check.
`terminal_gap_all_counts` and `terminal_gap_no_next_round` show that
status 2 sets `dma_terminal` and clears `dma_ov_empty` and `more_out`
for every count and limit, with no further drain in the pull.
`terminal_gap_commit` checks the write to `dma_more`. The three
`terminal_gap_guard_before_*` proofs locate the terminal checks on all
paths to the drain and stop calls. `terminal_gap_session_isolation`
excludes the next drain from both entry guards for either value of
`stopped` and `dma_more`. `terminal_gap_no_provider_stop` excludes a
hardware stop after the gap. This matters when Stop failed after disarming
the trigger or the collector stopped externally. A replacement stream
can already use the same generation. `terminal_gap_preserved` checks
that Stop, Decode and their DMA helpers never reset the flag directly.
Enable uses a slot initialized by `CtrlState::new`. Disable resets it
after collector cleanup. A successful Start clears the flag on an
existing object only after the backend starts.
`drain_passes_ops_retry` and `drain_client_ops_retry` check the observable
return status. A non-overflow success clears `overflow_seen`, even when a
later internal pass failed after a committed prefix. An error preserves it,
including a failed confirmation after a trigger produced no output.

With a saved identity, every path to an unchecked `stop_stream` in
`stop_worker` passes through `collector_status`, including SM-only Stop
retries. An error returns before the hardware call. A generation-bound
SM-only Stop skips the extra query. Before a terminal gap, Stop still
queries throughput plans.
`profiler_generation_bound_disable_no_query` shows that Disable and
Finalize skip the separate query for every plan when the stop callback
validates the generation. This allows teardown to finish when an external
close leaves peaks busy. Each checked callback receives the saved generation.
The proofs check the arguments and exclude a second, unchecked call
after an error. With a legacy callback, the provider can replace
the collector between the query and the call.

For a provider with `rupti_pm_auto_close_gen` but no
`rupti_pm_stream_stop_gen`, busy peaks still block unchecked stop.
`profiler_disable_busy_dma_guard` and `profiler_disable_partial_callbacks`
check the `-EBUSY` branch, running DMA, saved identity and both callback
tests. `profiler_disable_partial_close_dispatch` follows the branch to
the same checked close used after successful stop. Auto-close validates
the generation and stops the stream under the slot lock.
`profiler_disable_no_early_idle` excludes a direct stop call or a write
to `running` in Disable. A checked close returning `-ENODEV` followed
by busy peaks leaves the session running with close pending and returns
13. Disable or Finalize can retry with the original ring and handle.

`profiler_disable_other_stop_status` checks that each failed guard
preserves the original stop status. Only `-ENODEV` from the identity
check confirms loss. This includes a missing collector, generation zero
and a generation or DRAM mismatch. Other busy checks return 13 and
I/O errors return 27. Both preserve the ring and handle. If the check
fails after stop, retry skips the completed stop.

Disable releases the ring and clears the handle after confirmed loss
or a successful stop and close. For a successful stop with a known
generation and `close_gen`, `cleanup_status` returns zero directly.
The close checks the saved generation under lock. An unchecked close
still requires the separate ownership check. A backend `-ENODEV` requires
independent confirmation because an ioctl can fail on a live collector. A matching
identity returns 27 and an inconclusive check propagates its status.
Both leave cleanup retryable. Disable sets `pending_close` before the
close callback. While that handle owes a close, GetCounterAvailability
returns 13 without writing a mask. `profiler_pending_close_rejects_start_and_config`
checks that Start and SetConfig return 13 before changing the session.
Disable and Finalize can retry by generation even when the peak query
continues to return `-EBUSY`.

For a legacy collector, the stop or close errno must be `-ENODEV`
before cleanup probes the full or basic snapshot callback. A second
`-ENODEV` confirms loss. A missing callback or any other result keeps
the handle for retry.

Finalize and library unload use an acquire-release swap to claim each
profiler and host slot. Both skip busy slots and release each claim before
advancing. Only Finalize reports 12 for a busy slot. Deinitialize claims
both tables before calling `profiler_cleanup_locked`. Finalize and
Deinitialize make one pass, retain the first error and clear initialization
only on success. The MIR proofs for a cleanup failure place the
acquire-release gate reopen before the release store clearing the entry
flag, then `set_last_error(rc)` before return. This path skips runtime reset.

The destructor bypasses `profiler_shutdown` in a fork child. Otherwise it
clears claimed host handles and resets initialization after both loops.
For each claimed PM slot, `cleanup_pm_slot_locked` dispatches to Disable
or an unpublished pending close. The retry proofs check the extracted
zero initial counter, both comparisons against eight, and the increment
on status 13. Only that status can reach the 1 ms monotonic sleep, and
the last increment skips it. The nonbusy and exhausted branches cannot
sleep or call cleanup again. `profiler_shutdown_calls_bound` uses the
extracted branch targets with the tested counter and status values to
bound calls by eight minus the starting attempt. A control-flow walk
alone allows either outcome at each comparison.

`profiler_pin_before_worker` places `pin_self_noload` before thread creation
on the polling path. The loader checks use the function’s own address and
`RTLD_NOW | RTLD_NOLOAD` (0x6). A null result bypasses creation.
Creation failure closes the pin. Success stores it alongside the thread
handle. DMA skips the pin. `profiler_worker_join_before_unpin` requires
a join before release. The branch proofs exclude release on join failure
and during finalization. A normal successful join drops a nonnull pin.

On terminal error, `profiler_shutdown_live_polling_keeps_ring` excludes
ring release, reader reset and access to the configuration on the unjoined
polling path. DMA and stopped workers take the release and reader reset
path. Both paths reset control state and clear the object. Loader reference
counts and thread semantics remain platform assumptions. A failing provider
may keep its collector open, and the retry bound does not bound time spent
inside a backend call.

A full ring or 16 rounds can defer confirmation. The stopped short-read
branch clears `dma_ov_empty` on a nonempty clean result and returns to
the round guard without touching `more_out`. For a positive read limit,
`profiler_dma_stopped_exhaustion` covers reads without an explicit terminal
gap. A clean empty read or a second stopped empty overflow signals
exhaustion in that case. A first retryable empty overflow
sets the retry bit and keeps the tail open. An error changes neither the
retry bit nor the earlier rounds. `profiler_dma_stopped_retry_lockstep`
checks that the collector and CUPTI preserve equal retry bits across
errors, clean reads and empty overflows. A live short read still ends the pull.
A short live read without terminal status still requires a fresh check at Stop.
Once the tail and peak are both confirmed, Decode skips hardware reads
and peak queries for the rest of the ring.

The Decode proofs check the DMA guard on the skipped-drain flag and
the pull. The completion proofs cover all 32 combinations of `dma_stream`,
`dma_terminal`, `dma_more`, `stopped` and the skipped drain.
`profiler_polling_end_of_records`
shows that `more_hw` is always false for polling. With room
left, the ordinary reason helper selects `END_OF_RECORDS` (2), including
during live polling. Before a terminal gap, a skipped live DMA read can miss
new packets. After Stop, only `dma_more` indicates a pending DMA drain.
With space left, Decode reports `OTHER` (0) for a pending drain and `END_OF_RECORDS` (2) otherwise.
A full image takes precedence and yields `COUNTER_DATA_FULL` (1).
A stopped stream with a confirmed tail releases the ring as soon as the
reader reaches the published end, including on a successful peak retry.
`profiler_decode_final_retry` checks this case with DMA enabled, a skipped
drain and `dma_more` clear. Start and release clear `dma_more` and `dma_ov_empty`.
Ring release preserves `dma_terminal`.

The first append replaces both peaks. Later appends retain the larger LTS
rate. A full image keeps its original peaks.
The ordering checks cover the extracted calls and operands. Atomic execution,
hardware counters, reported topology and clocks, and per-slice sustained
rates remain outside the arithmetic proofs.

## Production source

[Run the count](../tests/budget.sh) with `tests/budget.sh`. Each physical
line containing code counts once, including lines with trailing comments.
Blank and comment-only lines are excluded.

| Production source | SLOC |
| --- | ---: |
| Verified safe Rust modules (`src/core/`) | 11,812 |
| Native atomic adapter (`src/ffi/atomic.rs`) | 113 |
| Thin C ABI/OS/ioctl boundary & build script (`src/ffi/`, `src/lib.rs`, `build.rs`) | 2,840 |
| CUPTI layer, wrapper inputs and build script (`cupti/`) | 23,475 |
| Public headers | 217 |
| Total | 38,457 |

The verified core accounts for **30.71%** of production SLOC. The native
TCB accounts for **26,645 SLOC (69.29%)**, including the 113-line atomic
adapter and 26,532 SLOC at the FFI/C boundary. The ratio of verified core
to FFI/C is 0.445. Rust FFI and CUPTI contain
**2,134** `unsafe` blocks, zero `transmute` uses and a maximum cyclomatic
complexity of 20. Counting the core as well gives the same maximum.
`metric_value` and `metric_control` each score 10. The same method gives 14 for `stream_start_slot_ops`, 18 for `start_attempt_ops`,
12 for `discard_stream_backlog_ops`, 18 for `prepare_periodic_setup_ops`,
13 for `activate_periodic_stream_ops`, 4 for `stream_stop_slot_ops` and 5 for `stream_drain_slot_ops`.
Programming scores 14 in `program_rank_ops`. The drain helpers reach 20 in `drain_client_ops`, 16 in
`drain_batches_ops` and 16 in `drain_span_ops`. Other core drain helpers score at
most 10. In CUPTI, `drain_dma_samples` scores 18, `pull_dma_samples` 10,
`stop_worker` 15 and `decode_completion` 8.
Refs [#86](https://github.com/eunomia-bpf/rupti/issues/86). Live-GPU
SM-per-TPC roll-up calibration, multi-FBP addresses and NVLink routing
remain open. The multi-FBP unicast stride and NVLink PMM hardware
calibration are explicitly still open in #86; DRAM byte versus sector
scaling is settled in code by the 32-byte sector scale in
`sector_rate`.
The inherited snapshot worker calls `pthread_join` without a timeout.
Bounding that shutdown wait remains a follow-up outside these proofs.
Both x86-64 CUPTI profiles have **66 bytes** of
`PT_TLS` and **26,624 bytes** of `.data`.

All 57 `cargo test --workspace` test results pass (53 rupti + 4 rupti-cupti, one filtered subprocess run).
The native suites pass 391/391 C ABI and DMA negative cases and 246/246
negative cases per CUPTI profile. Six additional cases per profile cover
the partial provider, including retries and replacement. The profiler
regressions also exercise
session rejection across profiles and library reloads, busy Enable and Start,
busy Stop, Disable and Finalize, DRAM-only plans, collector loss and
replacement at an unchanged DRAM rate, a full 299-sample ring on retry
with and without an intervening Stop,
GB110 bursts at 102%, borrowed collector replacement,
a higher LTS peak in the 17th DMA batch after a skipped Stop drain,
a two-sample first image with a 4,096-cell ring, SM-only decoding during
provider failures, a provider loaded after Start, recovery from `-ENODEV`
during a refresh, replacement between reads or during an empty tail read,
legacy stop and close errors, a counter reset during a busy tick, a busy
final snapshot, confirmed overflow before a failed tail read, partial
drain errors on both live and stopped streams, provider loss after Stop,
immediate restart after a final peak retry, byte-for-byte preservation
of a full 136-byte image and nonzero OpenRM widths on unified GPUs.

The extracted code includes ring and clock coordination, RM sampling,
graph and timeline operations, activity records and counter setup,
rollback, teardown and DMA draining. The proofs cover
[ring operations](../verification/Rupti/Proofs/RingAtomicFfi.lean),
[RM and graph operations](../verification/Rupti/Proofs/RmGraphFfi.lean),
[timelines](../verification/Rupti/Proofs/TimelineProof.lean),
[records](../verification/Rupti/Proofs/Records.lean),
[CUPTI helpers](../verification/Rupti/Proofs/CuptiOps.lean),
[profiler operations](../verification/Rupti/Proofs/ProfilerFfi.lean) and
[counters](../verification/Rupti/Proofs/CountersFfi.lean). Volatile
reads, fences, system calls and C ABI wrappers remain native. The safe
atomic adapter in `src/ffi/atomic.rs` is excluded from extraction.

The counts group files by module. They include type declarations and
compile-time layout checks. Proof coverage is measured separately by
extracted function. The count includes the wrapper generator and its
`cupti/c/apis` input once each. Generated output, tests, benchmarks,
external libraries and the toolchain are outside this source metric.

[Validator completeness](../verification/Rupti/Proofs/Completeness.lean)
gives acceptance and rejection conditions for RM requests, register
operations and batches, PMA spans, FECS acknowledgement, correlation
pushes, activity regions and cursors, and ring admission and recycling.
The trace specification includes both directions for register batches
and span availability.

## Interpreter and concurrency checks

`cargo +nightly-2026-11-25 miri test -p rupti --tests` executes the 53 tests
in the `rupti` workspace crate, including the atomic adapter. The 91
standalone OpenRM mock tests run natively through `tests/run.sh`.
The release stress test
runs four producers through a seven-slot queue with one consumer, verifies
all eight words in per-writer order and drains a known live suffix. Every
retry counts toward attempts. The test checks that attempts equal consumed
plus live plus dropped before testing saturation and reset. Miri uses a
smaller workload. Its results apply to the executions it observes.

## Reproduce

See [offline reproduction and ABI checks](reproducibility.md).

Install cargo-hax 0.5.1 and Lean 4.36.0. The pinned backend uses Charon
nightly-2026.12.03, Aeneas build-cfd79c8 and hax-lean v0.3.46. The first run
needs access to the dependencies. The [CI workflow](../.github/workflows/ci.yml)
lists downloads, checksums and the Mathlib cache setup.

```sh
verification/check.sh
```

This extracts to a temporary directory, compares the definitions, external
declarations and package pins byte for byte, checks for proof holes, then runs
`lake build` and the three activity mutation tests. To refresh after a Rust
change, use the following from the root,
review the generated diff and update the proofs.

```sh
verification/extract.sh
python3 verification/flow.py
verification/check.sh
```

The [package root](../verification/Rupti.lean) inspects transitive
dependencies of extracted declarations and proof namespaces. Only Lean's
standard propositional extensionality, classical choice and quotient soundness
are accepted. The generated external-function template contains no obligations.
The compiler, extraction translation, library semantics and Lean kernel are
part of the trusted base.

## Coverage and trace refinement

The coverage gate enumerates definitions returning `RustM` in the generated
function module. It excludes derived trait machinery and compiler internals.
It starts from theorem statements in the proof modules and follows referenced
definitions through specifications and extracted callees. A missing function
fails the build. Generated loop helpers are checked separately in the same
pass. This measures dependency reachability. Each theorem's postcondition
determines which behaviors it covers.

[Refinement](../verification/Rupti/Proofs/Refinement.lean) defines typed
operations, their extracted transitions, and the allowed results in
`AbstractProfiler`. For any valid initial state, `Refinement.trace` proves by
induction on `List TraceOp` that execution succeeds, every observation satisfies
its contract, and every intermediate state preserves the accounting invariants.

* The timeline tracks external IDs by domain, kernel headers, predecessor
  eligibility, graph replay, clock conversions, FECS intervals and report
  joins. Successful pops return the selected head's ID. Submissions equal
  retired entries plus FIFO occupancy plus refusals. Ring attempts equal
  retired entries plus live entries plus drops, including conflicts.
* PMA spans split at the stream boundary. An overflow rejects the read.
  Failed counter reads preserve the baseline. Successful reads give the
  wrapping difference from each previous counter. Accepted batches satisfy
  the chip bounds at every index.
* The sampler carries per-TPC partials across packets at a fixed 8-byte or
  9-byte width. The trace preserves the partial bounds, nondecreasing last
  clock value, table length and each slot's sample count. A replacement may
  change the PC and stall key stored in a slot.

The trace starts at the safe transition interface. Caller-supplied data
includes work, event observations, coherent DMA snapshots and register
profiles. It describes sequential calls and counts drops in natural numbers.
The operations do not reconstruct a concurrent CUDA application from its
binary or establish the validity of an external address.

## What the theorems say

| Source | Proven over extracted functions |
| --- | --- |
| [Clock](../verification/Rupti/Proofs/Clock.lean) | All inputs, exact 128-bit affine value, nondecreasing map, safe calibration and nondecreasing last successful conversion. Equal outputs are possible under integer division. |
| [Ring](../verification/Rupti/Proofs/Ring.lean) | Mask and remainder bounds for every positive capacity. Cursor safety and conservation by induction on arbitrary lists of pushes, pops and failed reservations. |
| [Event](../verification/Rupti/Proofs/Event.lean) | Active count bounded by array length, terminating reserve scan, valid indices, handle retention, generation advance, reset and stale checks, successful recycling and rejection of a second harvest. |
| [Activity](../verification/Rupti/Proofs/Activity.lean) | External ID allocation bounds, LIFO, reset and rejection. FIFO occupancy, wraparound, protected predecessor and decreasing poll count. Exact profile sizes, header reads, append bounds and cursor progress. Graph dispatch, ownership, completion and destruction accounting. |
| [CUPTI queries](../verification/Rupti/Proofs/CuptiOps.lean) | Exact callback ID bounds for all five domains, attribute widths, compute capability threshold, thread ID and profiler types, flag values and the index mapping for 18 result codes. |
| [RM](../verification/Rupti/Proofs/Rm.lean) | Total frame and response validation, exact allowed command/size pairs, address range, flags and caller identifiers. |

The DMA proofs use arbitrary machine words and slice lengths, with natural
numbers for accounting. The following results apply directly to the extracted
definitions.

| Source | Checked properties |
| --- | --- |
| [DMA](../verification/Rupti/Proofs/Dma.lean) | FECS empty and invalid cursor rejection, exact occupancy decrement, type filtering, interval bounds and reset. PMA split lengths, wrap and overflow safety. Graph bracket and bridge bounds, ownership and fork rejection. Report joins and cursor bounds. |
| [Graph boundaries](../verification/Rupti/Verification/Graph.lean) | Unique chain edges, borrowed start ownership, terminal events, registry limits and architecture selection. |
| [Protocols](../verification/Rupti/Proofs/Protocol.lean) | FECS snapshot drop accounting, bounded context state and intervals, graph scan termination, forward bridge reachability and exact-once slot draining. Batch-wide register soundness, SM address bounds, delta extraction, pushbuffer and QMD safety. |
| [PC](../verification/Rupti/Proofs/Pc.lean) | Exact field equations, reason and wave bounds, arbitrary-length byte-stream leftovers, reset on loss, at most four samples per packet, terminating hot table updates and saturating credit monotonicity. |
| [PC sampling RuntimeOrder](../verification/Rupti/Proofs/RuntimeOrder/PcSampling.lean) | MIR dominance for `cupti_pc_sampling_*` and `pc_stream_ffi_rupti_pc_stream_*`: backend load precedes slot claim, every claimed exit releases `slot.busy` (clearing `slot.ctx` on enable errors), `PC_TABLE_LOCK` release on every `claim_new` exit, `SavedErrno` around the cubin-CRC callback, and ownership checks before PC-stream operations. |
| [PC sampling](../verification/Rupti/Proofs/PcSampling.lean) | Umbrella module importing all 17 PC sampling proof modules. Exact period, stall-reason, lifecycle, attribute, DMA buffer-size, disarm-offset, Blackwell detection, errno, drain-plan, stall-mask and FNV-1a cubin CRC equations; partial-array reset length and value preservation. |

The graph adapter snapshots the node kinds, builds incoming masks with
`connect`, and drives `splice_step` once per rank. `Refinement.constructs`
folds this extracted step from zero over the enumeration. Each success
identifies the return of `advance` and the call to `plan` with the selected
kind. A refusal terminates the prefix. Each accepted rank contributes
three unique positions in start, original, end order. `spliceEdge` checks
the two handle lookups and the forward dependency between outer endpoints.
The registry holds at most 32 pairs, one completion and an optional
private reference, for a maximum of 66 owned events.

`lifecycle` follows claim, instantiate, launch, busy and successful polls,
destroy and release. `teardownSafe` covers arbitrary pending state and
both driver and cleanup outcomes. Successful driver destruction retires
the pending observation as a loss before clearing the executable. A
failed driver call retains ownership. Reclamation requires the same
process, no executable and no pending observation. A failed event cleanup
retains the owner for retry. Counters saturate. This concerns host ownership.
The CUDA driver must support deferred destruction of in-flight resources,
honor dependencies and return distinct live handles. Enumeration, rollback
calls, handle validity and physical completion remain driver obligations.

[TimelineProof](../verification/Rupti/Proofs/TimelineProof.lean) checks
lane context eligibility, vacant-slot insertion, distinct nonzero event
pairs, successful commit and cancellation. A lane reserves one of 16,384
slots so the oldest pending interval can borrow its predecessor's end.
Only the head retires. A flush can complete later slots and leave holes.
`balance` partitions the work for any list of observations into completions
(including explicit losses) and the remaining work. A second release
returns zero handles. The timestamp theorem clamps a rounded end to the
start and saturates both epoch additions. Chained intervals carry that end
forward. Independent streams need not finish in timestamp order. The
adapter must acquire a unique lane, pair tickets, perform the specified
queries and release each returned handle. Pressure polling visits at most
64 entries. Explicit flushes scan the lane.

The proofs of append and iteration concern offsets within a declared region.
The additional contracts below describe interleavings and external memory.
Hardware execution and actual address validity remain platform obligations.

[Boundary](../verification/Rupti/Proofs/Boundary.lean) and
[Contracts](../verification/Rupti/Proofs/Contracts.lean) check the shared
queue codec, timing arithmetic, OpenRM frames, return codes and cursor rules.
[Lifecycle](../verification/Rupti/Proofs/Lifecycle.lean) covers event reuse,
failure publication and queue recycling. [Stack](../verification/Rupti/Proofs/Stack.lean)
covers allocation through capacity and free-list reuse.
[Records](../verification/Rupti/Proofs/Records.lean) checks the encoded
activity header, kernel timestamps and correlation field.
[Sampling](../verification/Rupti/Proofs/Sampling.lean) checks decoded
alignment, packet state and per-slot monotonicity.

Native and AArch64 tests cover ABI layout, symbol versions, raw memory
access, threaded publication, callbacks and driver failure paths.

## Preload safety

[The top-level theorem](../verification/Rupti/Verification/MasterNonDestruction.lean)
`NonDestruction.universal_non_destruction` combines spatial isolation,
validator contracts, trace refinement and concurrent safety. Its domain
is the checked interfaces below. For example, the ELF contract accepts
only pinned lookup results supplied by the loader. ELF parsing, actual
mapping lengths and foreign code behavior remain outside Lean.

### Unbounded execution graphs

[WeakMemory](../verification/Rupti/Verification/WeakMemory.lean)
quantifies over an arbitrary event type and natural-number thread IDs.
`po` uses thread-local positions. `rf` supplies a unique source for each
read and `co` is strict and total on writes per location. RMW events have
distinct input and output values. `sw` includes release sequences and
release observations followed by a fence. RC11 uses the transitive closure
of program order and synchronization as happens-before. The ARMv8-A
fragment uses external observations, release and acquire order (STLR and
LDAR), DMB ISH and device-fence edges. Both require acyclicity and coherent
reads at the mapped operations. These are protocol-level axioms expressed
as theorem premises. The full instruction set, compiler lowering and
device cache maintenance are outside the proof.

* `Issued` records an actual successful `ring.claim` return. The proof
  derives the cursor increment, stamp and wrap guard from that call.
  `Tagged` connects the extracted order numbers to native event labels.
  The excluded `src/ffi/atomic.rs` adapter must issue the CAS, word
  transfers and sequence operations at the indicated addresses. It maps
  0, 1 and 2 to relaxed, acquire and release. Rust and C compiler lowering
  and the CPU implementation of each ordering remain trusted. A successful cursor CAS reads its immediate predecessor. Induction on
  the nonwrapping ticket gives uniqueness. Per-location coherence and
  program order put each writer's reservations in increasing ticket order. Slot sequence observations
  select publication or the preceding free by value and slot congruence.
  Induction backwards across arbitrary laps orders conflicting accesses.
  Coherence excludes older writes and future laps as sources of any of the
  eight words. The projection assumes the actual adapter uses the specified
  locations, sequence sources and program order with exclusive cold reset.
* `DeviceOrder` is the hardware contract. It requires publication after
  data writes, coherent snapshot and payload sources, and credit before
  overwrite. `profiler_poll_step` consumes FECS volatile cursor values
  or the supplied report cursor. An invalid or empty observation stops
  after the snapshot. A live observation authorizes the Acquire fence,
  the payload at get and the proposed next cursor. `hostDMA` builds a
  `DMA` witness including program order from header to fence to load to
  acknowledgement. `Lowering` requires that the native reader maps each
  trace position to the specified event, in increasing instruction order
  on the same thread. FECS publication still requires a successful ioctl.
  Report consumption commits only on a matching payload. PMA uses
  `span` before the host fence and relies on the caller for later reads.
  Volatile reads alone do not guarantee coherence. OpenRM ABI, mapping
  lifetime, DMA visibility and the compiler's fence mapping are trusted.
  The FECS theorem links the extracted next index and both drop counters
  to a retained record. PMA reads a prefix split at the end of
  the allocation. A producer publishes a coherent cursor after writing
  that prefix. The host fence follows the cursor observation. Reuse needs
  a credit from the current or a later acknowledgement by the sole reader.
  Under these device and driver contracts, each consumed position is below
  the published limit and its read precedes every later overwrite. A CPU
  fence alone cannot enforce the device contract.
* [Lifecycle ordering](../verification/Rupti/Verification/Concurrency.lean)
  derives the count bound and the encoded word from the initial zero and
  successful modifications. The native wrapper retries failed comparisons.
  Denied calls leave the word unchanged. The extracted gate rejects the
  reserved count and both flags. Active calls exclude a successful drain.
  `shimHistory` derives the abstract update for every successful
  acquire-release CAS, release subtraction, acquire-release reopen AND
  and acquire-release shutdown OR. The latter three use extracted operands.
  Finishing removes one active entry. Reopening preserves the exit bit.
  Shutdown prevents new admissions. `noCallback` denies dispatch when
  the Acquire check observes exit or the epoch is terminal. A callback
  already past its check can finish. Shutdown does not wait for it.
  Pairing admitted calls with normal returns and the correct thread is
  a caller and adapter obligation. `forkHandler` preserves the parent
  epoch on successful registration and permanently disables admission on
  registration failure or a child event. Finalization saturates the epoch.
  Release sequences order work before reclamation. A guarded trace tolerates
  arbitrary signal insertions.
  The [initialization proofs](../verification/Rupti/RuntimeOrder.lean)
  check that marker setup precedes `pthread_atfork`, that only the child
  receives `on_fork`, and that registration precedes the owner PID check.
  A foreign PID or failed handler registration disables admission even
  when marker setup reports success.

  Linux 4.14 and later can clear the `MADV_WIPEONFORK` marker before
  userspace runs. The child-only handler covers ordinary `fork()` on
  older kernels and QEMU linux-user before 8.0. QEMU 7.2 can accept
  the advice without clearing the page. The
  [marker proofs](../verification/Rupti/Proofs/RuntimeOrder/ActivityConfig.lean)
  check that a volatile read precedes `on_fork` for a wiped marker.
  After that call, execution reaches the same relaxed `GENERATION` load
  and comparison with `u32::MAX` as the null and intact marker paths.
  Admission reads the marker and generation without a syscall.
  Only a working wipe covers raw `clone(SIGCHLD)` and earlier child
  handlers. Kernel and libc behavior remain assumptions. The proof
  excludes raw clone, fork inside a callback or borrowed frame that
  resumes in the child, and effects of application-issued CUDA calls
  through cached targets.

### Queue ordering and progress

[Concurrency](../verification/Rupti/Proofs/Concurrency.lean) checks the extracted
reservation and gate decisions. A successful head CAS assigns a ticket. Eight word stores precede
release publication. The consumer acquires the ready sequence, reserves the
tail with a release CAS, reads eight words and releases the recycled sequence.
The last release controls reuse. The tail alone cannot grant write access.

* `linearize` projects each step to a ticket FIFO allowing spurious try
  failures. `conservation` counts an attempt at claim or refusal and a
  consumption at tail reservation. Attempts equal consumed tickets plus
  outstanding tickets plus drops, in natural numbers over any finite schedule.
  `distinct_claims`, `consumed_once` and `exclusive` separate epochs and owners.
  The extracted index equals the remainder for both capacities, 64 and 1,024.
* `publication` uses program order, reads-from, per-location coherence and
  release/acquire edges. It rules out sentinel, recycled, initial, older and
  later sources for a ready ticket. Each of the eight reads sees that
  ticket's write. The ARMv8 fragment assumes coherent atomic observations
  and the native event mapping. The proof derives the intervening handoffs
  from sequence values and reads-from sources.
  The compiler mapping and the complete architecture memory rules are trusted.
* A suspended peer cannot force a reservation to wait. The owned suffix
  decreases to publication or recycle without peer steps. A producer
  suspended before publication can prevent FIFO delivery indefinitely.
  Drop accounting and capture-depth updates use lock-free CAS retries.
  There is no per-thread wait-free bound under continuing contention.
  Enable masks, per-thread configuration and saturating losses are atomic
  transitions. Collection resets the counter and starts a new epoch.

### Address and permission checks

[MemorySafety](../verification/Rupti/Proofs/MemorySafety.lean) contains
12 theorems. `RegionMap` separates header, slots, activity windows, FECS
headers and records, PMA spans, PC storage, reports, RM data, outputs and
code. `spatial`, `rejected` and `frame` bound every byte of a checked access,
keep invalid stores inert and preserve other regions and executable text.
The extracted lemmas bound ring word addresses, appends, FECS and report
indices, both PMA segments, packet counts and RM response sizes.

The C layout uses a 24-byte header and 1,024 slots of 72 bytes each.
`rupti_ring_bytes()` is 73,752 on both supported targets. Attach or reset
only under exclusive access. Use the same layout on both ends and create
a fresh mapping when changing versions. No producer grows or unmaps it.
The caller supplies live, initialized, correctly typed, nonoverlapping
objects of the advertised size, including valid function pointers and DMA
snapshots. Numeric validation rejects null, misaligned or wrapping ranges
at checked boundaries. An aligned pointer can still be dangling or refer
to a shorter allocation. Release mappings only after the last user exits.

### Loader and callback contracts

[LoaderSafety](../verification/Rupti/Proofs/LoaderSafety.lean) contains
12 theorems. A lookup first tries RTLD_NEXT and then an already loaded
local library on a miss. The first pinned address wins publication.
A miss is retryable after dlopen. Constructors can run in any order,
including after the first intercepted call. The recursion bit is shared
by all lookup sites on one thread. Nested calls forward cached targets or
return CUDA error 3 if there is no target. Cached dispatch takes no loader
lock. First use of a different helper can still require a lookup.
Termination assumes that the system loader and forwarded functions return.
The dynamic linker, ABI selection, DSO lifetime and target identity are trusted.

[Redlines](../verification/Rupti/Proofs/Redlines.lean) contains 15
theorems. `callback_frame` and `callback_isolation` require normal return,
no retention of borrowed frames and writes limited to the permitted loan.
Serialize registration, subscription changes, graph access and finalization
with users of the affected objects. Keep callback code, user data and
activity buffers valid through delivery. External routines may set errno.
They must obey their ABI, return without unwinding and respect ownership.
The shim cannot enforce these requirements in a foreign function.

### Seven checks

`Redlines.seven` combines the following guarantees. The theorem uses
the checked declarations described below. The binary reader and build
tools remain outside the proof.

| Rule | Guarantee and boundary |
| --- | --- |
| Fork | Collection requires successful child-only `pthread_atfork` registration. A kernel-cleared marker protects the child even before the handler runs. Inherited cached calls can forward. Cold child calls fail without entering the loader. External CUDA fork behavior remains outside the contract. |
| Signal reentry | An interrupt at any guarded trace position preserves the outer frame. Static initial-exec TLS isolates recursion. Correlation allocation stops at 64 and a full push returns 12 unchanged. Calling arbitrary CUDA or loader routines from a signal handler is outside the guarantee. |
| Host errno | RM hooks preserve the input. Pre-call hooks restore it before forwarding and post-call hooks preserve the real function's result. |
| Descriptors | The preload and CUPTI activity shims open no descriptors (the optional explicit `rupti_pm_auto_open` OpenRM counter helper opens `/dev/nvidiactl` and `/dev/nvidiaN` on demand and closes them on teardown). The opener supplies close-on-exec descriptors above 2. A failed ioctl publishes no successful response. The caller must prevent descriptor reuse during a call. |
| Exit | Atomic admission rejects finalization with active users. Exit closes admission without freeing storage. Successful explicit finalization may start a new collection epoch. |
| Bounded output | Shim effects exclude stdio, disk writes and heap allocation. The drop counter saturates on overflow or after 256 conflicting updates and clears on read. Graph labels use fixed scratch storage for up to 16,384 nodes. Larger graphs retain the API name. Batch metadata above 65,536 entries is skipped. |
| Native ABI | CI checks 62 C exports (all 48 baseline symbols retained) and 87 versioned CUPTI exports per profile, hidden helpers, dependency versions, TLS and forbidden imports. The C shim has a 1,536-byte compiler frame limit. Rust uses no_std and a deliberately unresolved panic target with strict linking. |

The C tests trigger same-thread signal reentry, fork after activation and
recursive ELF lookup through an indirect function resolver. They exercise
late loading and cached forwarding on x86-64 and AArch64. These checks
complement the contracts. They do not prove instruction-level refinement,
global signal safety of host code or progress of external callbacks.

### ABI evidence for `Redlines.Accepted`

For each ELF file, `tests/run.sh` and `tests/cupti.sh` invoke
`tests/abi/check_abi_provenance.py`. It reconstructs the declarations used by
`Redlines.checkedArtifacts`, compares them with the Lean source and writes
a sibling `.checked.json` receipt with the SHA-256 digest, export names
and GLIBC versions. The host and two toolkit builds are checked separately.
The shell scripts also compare exact export lists against the ABI files.
The checks cover libc-only dependencies, GLIBC through 2.34, forbidden
imports, absence of the panic target, the Rust no_std declaration and
local static TLS for the shim. The 1,536-byte frame limit is a compiler
diagnostic enforced as an error. Total stack depth remains unbounded by that check. Source checks
verify the four users-word operations and their orders, both fork registrations
and the relative order of the cursor, fence, data and credit operations.
Lean does not parse binaries or prove that the toolchain preserved these
operations. The evidence applies only to the builds named by the receipts.

`tests/abi/headers.json` pins each input by revision and SHA-256. OpenRM supplies
the control and allocation declarations and the C56F channel fields. QMD
V03 and V05 come from the separate NVIDIA open-gpu-doc repository. The
layout probe compiles the relevant C declarations and compares native
sizes and offsets with the Rust types. Report checks perturb each input
bit in both slots. The cache is under `target/vendor-headers`. A cold run
needs access to the pinned upstream files and PyPI.

`tests/abi/check_cupti_layout.py` verifies wheel digests before compiling the
assertions in `tests/abi/cupti_layout.c` against NVIDIA CUDA 12.9 and 13.5
headers. The [ProfilerHost layout checks](../tests/abi/profiler_layout.cpp)
compare every field offset and structure size for the six discovery queries.
The CUDA 13 check also verifies the subscriber prefix. Compile-time bounds
reserve bytes 600–603 of the existing 4 KiB thread page for the last error.
Without a private page, the error read returns zero and the write is skipped.
Correlation push and pop return 12 without accessing a stack.
The MIR proofs check the order of validation, registry lookups, driver calls,
atomic updates and output writes on selected paths. Both toolkits contain
the 56-byte CudaEvent2 layout. The test reads bytes
produced by the Rust encoder into the declared types, including the
deprecated record versions used by each profile. It also checks the optional
224-byte Kernel11 declaration. Compatibility with other toolkit revisions
requires separate evidence. The negative tests count 16,385 runtime launches per profile,
including one warmup, with eight concurrent producers, subscription
changes, forced allocation failures and flushes. They also fork while
writers are live. The child bypasses profiling and cannot use inherited
subscriber state. The graph test races two mock executable lifecycles
against polling. A second fixture holds destruction inside the driver with
one instrumented node pending. It verifies that a concurrent flush and
another graph cannot consume the owned events, then checks their
release after destruction. Both fixtures use a mock driver.
