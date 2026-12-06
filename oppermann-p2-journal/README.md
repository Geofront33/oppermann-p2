# A prime or semiprime in each Oppermann half-interval

Ruixin Wang

For every integer \(n\ge2\), each open interval \((n^2,n(n+1))\) and \((n(n+1),(n+1)^2)\) contains a prime or a product of two distinct primes. The paper gives quantitative counts for the shared finite sieve and for the uniform large-height windows.

[Paper (PDF)](paper.pdf) · [LaTeX source](paper.tex) · [Lean proof](../oppermann-p2/OppermannP2/Analytic/FourRegimeTarget.lean)

## Supplementary files

- The independent arithmetic supplement replays the directed margins of all 181 refund bands. It also includes standalone checkers for the ordinary prefix, all 2,400 shared-sieve stages, the per-score quotes and the fees used in the 632 finite rows. The independent audit completed all four full runs. [Independent numerical checks](supplement/independent-checks/README.md)
- The companion paper on full square intervals supplies the cited rectangle estimates. [PDF](supplement/legendre-paper.pdf) · [LaTeX](supplement/legendre-paper.tex) · [Numerical supplement](supplement/legendre-numerical-verification.tar.gz)
- The archived finite cover used 99 rows. Its arithmetic and independent axiom audit are recorded in the [bridge table](supplement/bridge99.tsv) and [audit log](supplement/lean-axiom-audit.log). [SHA-256 sums](supplement/SHA256SUMS)

## Build the paper

Run `tectonic paper.tex` with Tectonic 0.17.0 or a current AMS-LaTeX installation. The source is a single TeX file.

## Replay the formal proof

The entry point is `OppermannP2.oppermann_p2_four_regimes`. The
[statement audit](../audit/FourRegimes.lean) checks the two open
intervals and the distinct-factor condition. The
[count audit](../audit/source_replay/AuditCounts.lean) checks the
paper's two quantitative results. The project uses Lean 4.35.0.
The [source replay instructions](../README.md#build-the-lean-proof-from-source)
give the pinned dependencies and certificate inputs.
