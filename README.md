# A prime or semiprime in each Oppermann half-interval

Ruixin Wang · Preprint and Lean formalization · v1

For every integer \(n\ge 2\), each open interval \((n^2,n(n+1))\) and \((n(n+1),(n+1)^2)\) contains a prime or a product of two distinct primes. The paper also gives a quantitative lower bound throughout the finite sieve bridge.

- [Preprint PDF](oppermann-p2-journal/paper.pdf) · [LaTeX source](oppermann-p2-journal/paper.tex) · [Supplement](oppermann-p2-journal/README.md)
- [Lean main theorem](oppermann-p2/OppermannP2/Analytic/VerifiedTarget.lean) · [Finite-bridge count](oppermann-p2/OppermannP2/Analytic/Stock64BridgeCounts.lean) · [Manuscript statement audit](audit/Manuscript.lean)
- [Verification report](VERIFICATION.md) · [Pinned dependencies](UPSTREAM.md) · [Third-party notices](THIRD_PARTY.md)

[Zenodo preprint (v1)](https://doi.org/10.5281/zenodo.24812382) · [GitHub release (v1)](https://github.com/Geofront33/oppermann-p2/releases/tag/v1)

## Replay from the archival source and data

The Git checkout contains the Lean sources and replay driver. The full bundle `oppermann-p2-v1.tar.zst` contains the numerical certificate inputs and the exact source tree used in the release audit. See the [GitHub release](https://github.com/Geofront33/oppermann-p2/releases/tag/v1) for the availability of the bundle. Its [SHA-256](oppermann-p2-v1.tar.zst.sha256) identifies the complete archive. Use a separate extraction directory for the full proof replay.

With the archive and the checksum file in the same directory, verify and extract them, then follow the archived README. The complete `SHA256SUMS` file applies to the unpacked archive.

```sh
shasum -a 256 -c oppermann-p2-v1.tar.zst.sha256
zstd -dc oppermann-p2-v1.tar.zst | tar -xf -
cd oppermann-p2-v1
shasum -a 256 -c SHA256SUMS
```

For a replay, install Lean through Elan and Python 3.10 or later. From the extracted release directory, prepare the pinned Mathlib cache and launch the source build.

```sh
(cd oppermann-p2 && lake exe cache get)
python3 replay.py
```

The build plan targets Lean 4.35.0 and builds the selected modules in dependency order, followed by the manuscript statement audit. Allow disk space for the unpacked data, Mathlib, and build artifacts. The proof artifacts used in the audited configuration occupied about 45 GiB. The default replay uses one worker with a memory limit of 22,500 MiB. See `python3 replay.py --help` for options.

The release audit rebuilt the final proof and selected certificate modules from the archive using isolated, pinned precompiled dependencies. A complete empty-cache rebuild is still outstanding. The verification report records the individual checks and an interpreter error encountered when separately rebuilding an older certificate.
