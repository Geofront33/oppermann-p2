# A prime or semiprime in each Oppermann half-interval

Ruixin Wang · Preprint and Lean formalization

For every integer \(n\ge 2\), each open interval \((n^2,n(n+1))\) and \((n(n+1),(n+1)^2)\) contains a prime or a product of two distinct primes.

The current proof gives explicit counts. Write \(X=n^2+2n\) and \(W_n=2\lfloor n/2\rfloor\). Each half contains at least \(\lceil W_n/32000\rceil\) such integers for \(X<2^{78}\), and at least \(\lceil W_n/3421467\rceil\) for \(2^{78}\le X<2^{489}\). If \(\log X\ge1000\), every open window \((A,B)\) with integer endpoints in \([n^2,X]\) and length \(H\ge0.99\sqrt X\) contains strictly more than \(H/(425\log X)\) such integers all of whose prime factors are at least \(X^{31/250}\).

- [Current Lean main theorem](oppermann-p2/OppermannP2/Analytic/VerifiedTarget.lean) · [Current statement audit](audit/Unified.lean)
- [v1 preprint PDF](oppermann-p2-journal/paper.pdf) · [v1 LaTeX source](oppermann-p2-journal/paper.tex) · [v1 supplement](oppermann-p2-journal/README.md)
- [Verification report](VERIFICATION.md) · [Pinned dependencies](UPSTREAM.md) · [Third-party notices](THIRD_PARTY.md)

[Zenodo preprint (v1)](https://doi.org/10.5281/zenodo.24812382) · [GitHub release (v1)](https://github.com/Geofront33/oppermann-p2/releases/tag/v1)

## Replay the current proof

The [release plan](module-plan.json) selects the dependency closure of `OppermannP2.Analytic.VerifiedTarget`. Download the three archives from the [Lean replay data release](https://github.com/Geofront33/oppermann-p2/releases/tag/lean-unified-replay). The shared archive carries the retained v1 inputs with their source paths and checksums. The other two carry the generated Lean sources and numerical inputs for the finite sieve. The six Legendre support tables and two revised D9 inputs are already in this checkout. [Finite-sieve archive layout](oppermann-p2/SPACED-REPLAY.md)

Verify the archive hashes and extract from the repository root using `zstd`.

```sh
shasum -a 256 -c oppermann-shared-inputs.tar.zst.sha256
shasum -a 256 -c oppermann-p2/spaced-archives.sha256
zstd -dc oppermann-shared-inputs.tar.zst | tar -xf -
zstd -dc oppermann-spaced-source.tar.zst | tar -xf - -C oppermann-p2
zstd -dc oppermann-spaced-runtime.tar.zst | tar -xf - -C oppermann-p2
(cd oppermann-p2 && shasum -a 256 -c spaced-assets.sha256)
```

From the repository root, use Lean 4.35.0 via Elan and Python 3.10 or later.

```sh
(cd oppermann-p2 && lake exe cache get)
python3 replay.py --check-plan
python3 replay.py
```

The first replay command checks the source map, import headers, pinned package imports and listed inputs. The second builds the source plan in dependency order and checks the statement and axioms of the main theorem and the three quantitative counts. By default, it uses one worker and a Lean heap limit of 22,500 MiB. See `python3 replay.py --help` for options.

## Replay the v1 archive

The 3.22 GiB bundle `oppermann-p2-v1.tar.zst` is held locally. The [archive SHA-256](oppermann-p2-v1.tar.zst.sha256) identifies that file. It contains its own build plan and driver for the v1 proof and manuscript.

If you have the archived bundle, verify and extract it in a separate directory. The complete `SHA256SUMS` file applies to the unpacked archive.

```sh
shasum -a 256 -c oppermann-p2-v1.tar.zst.sha256
zstd -dc oppermann-p2-v1.tar.zst | tar -xf -
cd oppermann-p2-v1
shasum -a 256 -c SHA256SUMS
```

The original bundle omits six Legendre sieve tables. After extracting and verifying the bundle, copy the `legendre-p2/*.rows` files from this checkout into the extracted `legendre-p2/` directory. The [support checksums](REPLAY-SUPPORT-SHA256SUMS) identify the six files and can be checked from the extracted release directory.

For a replay, install Lean through Elan, Python 3.10 or later, and `zstd`. From the extracted release directory, prepare the pinned Mathlib cache and launch the source build.

```sh
(cd oppermann-p2 && lake exe cache get)
python3 replay.py
```

The v1 archive audit used isolated, pinned precompiled dependencies. Its build artifacts occupied about 45 GiB. The verification report records the audited declarations and the source replay status.
