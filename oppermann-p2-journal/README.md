# A prime or semiprime in each Oppermann half-interval

Ruixin Wang

For every integer \(n\ge2\), each open interval \((n^2,n(n+1))\) and \((n(n+1),(n+1)^2)\) contains a prime or a product of two distinct primes. With \(h=\log_2(n^2+2n)\), the shared finite sieve gives counts on \(78\le h<524\) and \(524\le h<800\). A 24-band refund sieve joins the finite counts to a uniform analytic window count from \(h=988\). The analytic lower density retains the decay of the near-diagonal error.

[Paper (PDF)](paper.pdf) · [LaTeX source](paper.tex) · [Lean proof](../oppermann-p2/generated/current/FourRegimeVerified988.lean)

## Supplementary files

- The independent arithmetic supplement preserves the preceding version's 181 refund bands and its 632-row, 2,400-stage finite sieve, together with the prime-window checker. The current version's 702 stopped rows, 552 fixed-checkpoint rows and 24-band bridge are covered by the source replay. [Archived independent numerical checks](supplement/independent-checks/README.md)
- The companion paper on full square intervals supplies the cited rectangle estimates. [PDF](supplement/legendre-paper.pdf) · [LaTeX](supplement/legendre-paper.tex) · [Numerical supplement](supplement/legendre-numerical-verification.tar.gz)
- The archived finite cover used 99 rows. Its arithmetic and independent axiom audit are recorded in the [bridge table](supplement/bridge99.tsv) and [audit log](supplement/lean-axiom-audit.log). [SHA-256 sums](supplement/SHA256SUMS)

## Build the paper

Run `tectonic paper.tex` with Tectonic 0.17.0 or a current AMS-LaTeX installation. The source is a single TeX file.

## Replay the formal proof

The entry point is `OppermannP2.FourRegimeVerified988.oppermann_p2`. The
[statement and count audit](../audit/source_replay/Audit988.lean)
checks both open intervals, the distinct-factor condition and
the three quantitative bounds. The project uses Lean 4.35.0.
The [source replay instructions](../README.md#build-the-lean-proof-from-source)
give the pinned dependencies and certificate inputs.
