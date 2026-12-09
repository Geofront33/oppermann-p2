# A prime or semiprime in each Oppermann half-interval

Ruixin Wang · Preprint and Lean formalization

For every integer \(n\ge 2\), each open interval \((n^2,n(n+1))\) and \((n(n+1),(n+1)^2)\) contains a prime or a product of two distinct primes.

Write \(X=n^2+2n\), \(h=\log_2 X\) and \(W_n=2\lfloor n/2\rfloor\). The proof uses a direct construction for \(h<78\), a finite sieve for \(78\le h<800\), explicit D9 estimates for \(800\le h<988\), and a uniform analytic estimate for \(h\ge988\). The finite sieve gives at least \(\lceil W_n/3421467\rceil\) qualifying integers per half for \(78\le h<524\), and at least \(\lceil W_n/1411829\rceil\) for \(524\le h<800\). In the analytic range, every open window of length \(H\ge0.99\sqrt X\) with integer endpoints in \([n^2,X]\) contains strictly more than

\[
\frac{H}{\log X}\left(0.02293-0.02243\left(\frac{2^{988}}{X}\right)^{1/50}\right)
\]

qualifying integers whose prime factors are all at least \(X^{31/250}\).

- [Paper (PDF)](oppermann-p2-journal/paper.pdf) · [LaTeX source](oppermann-p2-journal/paper.tex) · [Earlier preprint on Zenodo](https://doi.org/10.5281/zenodo.24900045)
- [Lean proof](oppermann-p2/generated/current/FourRegimeVerified988.lean) · [Statement and count audit](audit/source_replay/Audit988.lean)
- [Verification report](VERIFICATION.md) · [Pinned dependencies](UPSTREAM.md) · [Third-party notices](THIRD_PARTY.md)

## Build the Lean proof from source

Install Elan, Python 3.10 or later, Git, `curl`, `tar` and `zstd` on macOS or Linux. Run the following command from the cloned repository.

```sh
python3 replay-source.py
```

The script downloads and verifies the certificate inputs, fetches the pinned Lean dependencies and builds the proof from an empty project library. It then audits the existence theorem, the finite-sieve counts, the analytic window count and their axioms. See the [replay input manifest](audit/source_replay/ASSETS.md) for the download names and checksums.

All 13,947 modules passed source replay from an empty output library under Lean 4.35.0. The replay takes several hours and requires substantial disk space and RAM. The runner schedules two memory-intensive seeds in isolation. Use `--resume` to continue an interrupted build in the same checkout, or `--prepare-only` to verify inputs and resolve imports before compiling. The logs are in `oppermann-p2/.lake/source-replay`. Run `python3 replay-source.py --help` for build options.
