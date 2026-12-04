# A prime or semiprime in each Oppermann half-interval

Ruixin Wang, preprint v1 dated 4 December 2026.

For every integer \(n\ge2\), the open intervals \((n^2,n(n+1))\) and \((n(n+1),(n+1)^2)\) each contain a prime or a product of two distinct primes. The article also gives an explicit count for each half-interval throughout the finite sieve bridge.

[Preprint](paper.pdf) · [LaTeX source](paper.tex) · [Chinese proof guide](../oppermann-p2/PROOF.md)

## Supplementary files

- [Bridge table](supplement/bridge99.tsv) records the 99 closed height intervals and the integer comparison on each row. If \(G,F,T,S\) denote the columns \(\texttt{gross},\texttt{head_cap},\texttt{tail_cap},\texttt{square}\), then the original reserve is \(G-F-14{,}000-T-S\). The minimum is \(1{,}127{,}307\), attained at \([29792,29836]\). The last two columns use the two wheel restrictions described in the paper. The table illustrates the arithmetic comparison. The recurrence, address and rounding proofs that justify its entries are in the Lean project.
- The fixed companion paper on full square intervals is included as [PDF](supplement/legendre-paper.pdf) and [LaTeX](supplement/legendre-paper.tex), with its [numerical supplement](supplement/legendre-numerical-verification.tar.gz). These are the versions referred to by the A and D equation numbers in the preprint.
- [Lean axiom audit](supplement/lean-axiom-audit.log) records the main existence theorem and both finite-bridge count declarations. [SHA-256 sums](supplement/SHA256SUMS) identify the companion files, bridge table, and audit.

## Build the paper

Run `tectonic paper.tex` with Tectonic 0.17.0 or a current AMS-LaTeX installation. The source is a single TeX file.

## Replay the formal proof

The main entry is `OppermannP2.Analytic.VerifiedTarget`. The separate [Oppermann proof project](../oppermann-p2/) contains the finite inputs and their replay. It uses Lean 4.35.0, Mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679`, the compact ordinary RH theorem at revision `72fead102f663d5c7a407964a13dc0cf9d977207`, and the Schoenfeld formalization at revision `0e52d7b1a83fb548f6395546828a923a2e3d9627`. The [versioned import map and generated certificate recipes](../oppermann-p2/FORMALIZATION.md#有限段与总接合的冷重放来源) describe the remaining inputs.

With the dependencies built and the stated Lean import path in place, run the following from the proof project root.

```sh
lake env lean -j1 -M22500 scripts/audit_quadratic_stock64_target.lean
```

The audit uses the prepared proof artifacts. An independent replay from source requires the Oppermann inputs, the specified Legendre Lean modules and the generated certificate sources listed in the import map.
