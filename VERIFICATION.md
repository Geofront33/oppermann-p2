# Manuscript and Lean verification

## Source replay

The [source replay](README.md#build-the-lean-proof-from-source) targets `FourRegimeVerified988`. Its [audit](audit/source_replay/Audit988.lean) checks both strict open intervals, the distinct-factor condition, the two finite-sieve counts and the analytic window count with the prime-factor cutoff. All four declarations use only `propext`, `Classical.choice`, and `Quot.sound`.

The target completed source replay from an empty output library on December 9, 2026. All 4,916 project modules and 9,031 pinned package modules compiled under Lean 4.35.0. The [cold replay receipt](audit/source_replay/current-cold-replay.json) records the run. A separate preparation check verified the public release inputs, source hashes and all logical imports against the [portable source plan](audit/source_replay/current-plan.jsonl). The 81 relocated trace sources differ from the cold inputs only in the path strings used to read byte-identical certificates. The public audit was checked against the cold output library.

## Earlier source replay

The previous release compiled 24,640 modules from an empty output library on December 7, 2026. Its [receipt](audit/source_replay/cold-replay.json), [statement audit](audit/FourRegimes.lean) and [count audit](audit/source_replay/AuditCounts.lean) document the earlier proof.

## Independent numerical replay of the earlier release

The Python checkers passed all 44 segmented prime windows, all 128 ordinary prefix steps, all 2,400 shared-sieve recurrence stages, all 14,946,736 score obligations, and all 110,066 fee packets. The final directed comparisons passed for all 632 shared-sieve rows and 181 refund bands. The [numerical receipt](audit/source_replay/numerical-replay.json) records the counts and scope. The [independent checker commands](oppermann-p2-journal/supplement/independent-checks/README.md) use the frozen numerical inputs and directed analytic bounds.

## Earlier checks with precompiled dependencies

An earlier source-plan preflight checked 15,621 source headers, 46,525 planned import edges, 195 external imports against the pinned caches, and all listed replay inputs. The shared support archive was read back against its manifest. Its 106 terminal filenames match the corresponding archived and research inputs byte for byte. `D9TerminalSpatialInput1168` and `D9TerminalSpatialInput1435` rebuilt from the relocated inputs with precompiled dependencies.

The 105 modules in `OppermannP2.Analytic.HeadTail` rebuilt under their current names with pinned precompiled dependencies. Worktree replays also rebuilt both finite proof entrances and certificate samples. The combined `VerifiedTarget` and its independent statement audit passed under Lean 4.35.0. These checks predate the source replay of the four-regime target.

## Earlier release archive checks

The paper PDF, LaTeX source, and Lean proof entry point were extracted from the release archive and checked byte for byte against the audited versions. All 30,252 SHA-256 entries in the archive passed. Lean's import parser checked the 17,570 modules in the source build plan and its 40,350 internal import edges.

The archive audit used the pinned Lean 4.35.0 toolchain and an isolated cache of precompiled dependencies. It rebuilt two generated certificate samples and the final modules for the continuation, existence theorem, and finite-bridge count directly from the archived sources. The separate [manuscript statement audit](audit/Manuscript.lean) checked the two strict open intervals, the distinct-factor condition, and the finite logarithmic height range and integer count ceiling. The audited statements use the axioms `propext`, `Classical.choice`, and `Quot.sound`. The analytic dependencies, including ordinary RH and Schoenfeld's estimates, have pinned formal proof sources listed in [UPSTREAM.md](UPSTREAM.md).

The precompiled artifacts of the earlier archive occupied about 45 GiB. The earlier legacy certificate issue was outside this isolated archive check. The current replay receipt applies to the dependency closure of the four-regime target.

A release follow-up found six Legendre sieve tables referenced by `LegendreP2.Certificate` and `LegendreP2.FiniteMargins` that are absent from the original bundle. Those source-level file reads were not exercised by the isolated check with precompiled dependencies. The six tables in this checkout were recovered from the Legendre revision pinned in [UPSTREAM.md](UPSTREAM.md). Both modules rebuilt successfully with these inputs and the pinned precompiled dependencies.
