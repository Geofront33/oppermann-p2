# Replay of the initial and finite Oppermann proofs

Let `X = n^2 + 2*n`. The initial theorem `HalfTerminalFive.counts_before_transition` gives the two half-interval counts when `n ≥ 2` and `(n+1)^128 ≤ 2^4992`. This includes `X < 2^78` since `(n+1)^2 = X+1`.

For `2^78 ≤ X < 2^489`, `OppermannP2.spacedSix_count` gives at least `ceil(W_n/3421467)` eligible integers in each half, where `W_n = 2*halfRadius n` is the integral tent width. `OppermannP2.spacedSix_holdsAt` gives existence. The 632 budget rows share 2400 checked sieve stages and 300 checked groups of physical quotes. The two endpoint files retain their original logical module names `SpacedInitialCounts` and `SpacedSixVerified`.

## Source and numerical inputs

`spaced-module-plan.json` maps each finite-proof module to its source relative to the repository root. Runtime filenames are relative to this directory. The compiler runs with this directory as its working directory. The initial prime certificate is read beside `AdaptivePrimeWindow.lean`.

Get `oppermann-spaced-source.tar.zst` and `oppermann-spaced-runtime.tar.zst` from the corresponding proof release or its replay bundle. Verify the archive checksums from `spaced-archives.sha256`. Then extract both archives from this directory and verify the members.

```sh
shasum -a 256 -c spaced-archives.sha256
zstd -dc oppermann-spaced-source.tar.zst | tar -xf -
zstd -dc oppermann-spaced-runtime.tar.zst | tar -xf -
shasum -a 256 -c spaced-assets.sha256
```

The source archive supplies 4149 generated Lean modules under `generated/spaced`. The runtime archive supplies 5174 files under `generated/spaced-inputs`. Lean reads the listed frame, marked-address and coefficient inputs while elaborating the certificates. The tracked Lean support and sources from these two archives are the inputs to the repository's source replay driver.

The original full finite-sieve theorem passed in Lean 4.35.0 with `propext`, `Classical.choice` and `Quot.sound`. A relocation check recompiled the worktree sources for `EarlyCoverage`, `SpacedInitialCounts`, `LatticeFrame2400`, `SpacedQuoteRunLiterals`, `SpacedQuotes2393Data`, `SpacedQuotes2393Archive` and `PackedSharpFee4992Data`, using the portable raw inputs and existing compiled dependencies. The checked dependency headers of all 4164 bare modules agree with the source plan.
