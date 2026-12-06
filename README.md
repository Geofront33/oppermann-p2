# A prime or semiprime in each Oppermann half-interval

Ruixin Wang · Preprint and Lean formalization

For every integer \(n\ge 2\), each open interval \((n^2,n(n+1))\) and \((n(n+1),(n+1)^2)\) contains a prime or a product of two distinct primes.

Write \(X=n^2+2n\) and \(W_n=2\lfloor n/2\rfloor\). The four-regime proof starts with a direct construction for \(X<2^{78}\). Each half contains at least \(\lceil W_n/3421467\rceil\) qualifying integers for \(2^{78}\le X<2^{489}\). If \(\log X\ge1000\), every open window \((A,B)\) with integer endpoints in \([n^2,X]\) and length \(H\ge0.99\sqrt X\) contains strictly more than \(H/(425\log X)\) such integers all of whose prime factors are at least \(X^{31/250}\).

- [Paper (PDF)](oppermann-p2-journal/paper.pdf) · [LaTeX source](oppermann-p2-journal/paper.tex) · [Zenodo](https://doi.org/10.5281/zenodo.24900045)
- [Lean proof](oppermann-p2/OppermannP2/Analytic/FourRegimeTarget.lean) · [Statement audit](audit/FourRegimes.lean) · [Count audit](audit/source_replay/AuditCounts.lean)
- [Verification report](VERIFICATION.md) · [Pinned dependencies](UPSTREAM.md) · [Third-party notices](THIRD_PARTY.md)

## Build the Lean proof from source

Install Elan, Python 3.10 or later, Git, `curl`, `tar` and `zstd` on macOS or Linux. Run the following command from the cloned repository.

```sh
python3 replay-source.py
```

The script downloads and verifies the certificate inputs, fetches the pinned Lean dependencies and builds the proof from an empty project library. It then audits the existence theorem, the two quantitative results and their axioms. See the [replay input manifest](audit/source_replay/ASSETS.md) for the download names and checksums.

The four-regime proof passed a clean source replay of all 24,640 modules under Lean 4.35.0. The replay takes several hours, substantial disk space and enough RAM for its largest modules. The runner automatically schedules three memory-intensive modules in isolation. Use `--resume` to continue an interrupted build in the same checkout, or `--prepare-only` to verify inputs and resolve imports before compiling. The logs are in `oppermann-p2/.lake/source-replay`. Run `python3 replay-source.py --help` for build options.
