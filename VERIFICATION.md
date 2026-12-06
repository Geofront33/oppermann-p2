# Manuscript and Lean verification

## Current proof

The default replay targets `OppermannP2.Analytic.VerifiedTarget`. The [current statement audit](audit/Unified.lean) checks both strict open intervals and the distinct-factor condition, the two finite count bounds, and the high-window count with the prime-factor cutoff. It checks the dependencies of the final proof and allows only `propext`, `Classical.choice`, and `Quot.sound`.

The source-plan preflight checked 15,621 source headers, 46,525 planned import edges, 195 external imports against the pinned caches, and all listed replay inputs. The current shared support archive was read back against its manifest. Its 106 terminal filenames match the corresponding grouped v1 and research inputs byte for byte. `D9TerminalSpatialInput1168` and `D9TerminalSpatialInput1435` rebuilt from the relocated inputs with precompiled dependencies.

The 105 modules in `OppermannP2.Analytic.HeadTail` rebuilt under their current names with pinned precompiled dependencies. Worktree replays also rebuilt both finite proof entrances and certificate samples. The combined `VerifiedTarget` and its independent statement audit passed under Lean 4.35.0. A full clean-cache build remains outstanding.

## v1 archive

The paper PDF, LaTeX source, and Lean proof entry point were extracted from the release archive and checked byte for byte against the audited versions. All 30,252 SHA-256 entries in the archive passed. Lean's import parser checked the 17,570 modules in the source build plan and its 40,350 internal import edges.

The archive audit used the pinned Lean 4.35.0 toolchain and an isolated cache of precompiled dependencies. It rebuilt two generated certificate samples and the final modules for the continuation, existence theorem, and finite-bridge count directly from the archived sources. The separate [manuscript statement audit](audit/Manuscript.lean) checked the two strict open intervals, the distinct-factor condition, and the finite logarithmic height range and integer count ceiling. The audited statements use the axioms `propext`, `Classical.choice`, and `Quot.sound`. The analytic dependencies, including ordinary RH and Schoenfeld's estimates, have pinned formal proof sources listed in [UPSTREAM.md](UPSTREAM.md).

A full build starting from empty proof caches remains unverified. The audited precompiled artifacts occupied about 45 GiB. A separate attempt to rebuild the legacy certificate `FiveSharedRows146To441Data` encountered an `unknown declaration` error in Lean's interpreter. The same error occurred with the original project and its existing cache. This module remains to be checked during a full source rebuild.

A release follow-up found six Legendre sieve tables referenced by `LegendreP2.Certificate` and `LegendreP2.FiniteMargins` that are absent from the original bundle. Those source-level file reads were not exercised by the isolated check with precompiled dependencies. The six tables in this checkout were recovered from the Legendre revision pinned in [UPSTREAM.md](UPSTREAM.md). Both modules rebuilt successfully with these inputs and the pinned precompiled dependencies.
