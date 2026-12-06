# Independent numerical checks

Use Python 3.10 or newer. The portable run uses only the files in this
directory and Python's standard library.

```sh
shasum -a 256 -c SHA256SUMS
python3 -B check.py
```

The run verifies the initial range's parameter inequalities, the final
integer comparisons for all 632 shared-sieve rows, and the directed
margin comparisons for all 181 active D9 bands. It also verifies the
union of the D9 interval domains. Pass
`--d9-report /tmp/d9-margins.tsv` to regenerate the per-band ledger.

## Initial range

[prime-window-bands.tsv](prime-window-bands.tsv) gives the 29 rows of
two-window parameters. The portable checker also searches the two open
half-intervals for $2\leq n\leq512$ and verifies the four fixed-prime
parameter rows. Add `--prime-windows` to regenerate prime anchors using a
segmented sieve and verify all window gaps. The full run verified all 44 distinct windows.

## All 181 D9 bands

[d9-all-margins.tsv](d9-all-margins.tsv) gives the lowest integer floor
of the directed margin comparisons for each band. The common score
cover is $[1956,5788)$, with 25 overlaps, and row 181 contains the
seam at score 5772. The checker reconstructs the union from
[d9-bands.tsv](d9-bands.tsv). A `rootBand` row is converted using the
integer switch in Section 1 of the paper.

The [corrected band-12 formulas](d9-band12-formulas.tsv) give the active
parity chords and directed fees. Their [eight comparisons](d9-band12-margins.tsv)
give the minimum **22,364,381** at score 2007 after slack. Band 122 has
the smallest margin floor in the complete ledger, **one** fixed-point
unit at the active spatial cap.

The portable inputs distinguish formulas for literal or scaled endpoints,
direct integer comparisons, and signed chords. The opening example also
replays 768 marked and 2,768 pair terms. The higher terminal bands include
the sparse D3 and A8 words needed to recompute the gross, harmonic,
late-marked and pair contributions. For the 53 terminal bands with
individual rectangle choices, the script also checks the integer power
enclosures and spatial charges. Where a proof uses a previously certified
aggregate, the portable table uses that directed input. See
[D9 source extraction](D9-SOURCE-EXTRACTION.md) for the exact scope of
each replay and how to re-extract the frozen data.

## The 632 shared-sieve rows

[spaced-six-rows.tsv](spaced-six-rows.tsv) gives the $\ell,u,B,U$
inputs for the final integer comparisons. The smallest reserve is
**5,008,573** and the largest required count divisor is **3,421,467**.
Both occur at $[31295,31296]$.

To verify the certificate from the frozen states, set `lean_root` to the
Lean project directory containing `generated/spaced`, `generated/spaced-inputs`
and `spaced-assets.sha256`. Hydrate the input archives using
[the numerical input instructions](../../../oppermann-p2/SPACED-REPLAY.md).
The commands read the archives and the generated source literals as data.
They do not run Lean.

```sh
python3 -B check_spaced_prefix.py "$lean_root/generated/spaced-inputs"
python3 -B check_spaced_recurrence.py \
  "$lean_root/generated/spaced-inputs/spacing6" spaced-group-candidates.tsv
python3 -B check_spaced_quotes.py "$lean_root"
python3 -B check_spaced_fee_packets.py "$lean_root" --head-mass-directory .
python3 -B check.py --spaced-source-root "$lean_root"
```

| Check | What it recomputes | Verified scope |
|---|---|---|
| [Ordinary prefix](check_spaced_prefix.md) | The 128 steps from the fixed cutoff-$2^{13}$ seed and all 2,000 coefficient bounds from actual primes in the small blocks, ending at the main recurrence's stage-zero frame | All 2,000 coefficient bounds and all 128 ordinary steps |
| [Recurrence](check_spaced_recurrence.md) | Both ordinary columns and every retained marked offer on stages 1–2400, with directed rounding, retained predecessor addresses and frame checksums | All 2,400 stages, 163,430,400 ordinary words and 26,807,110 retained marked words |
| [Per-score quotes](check_spaced_quotes.py) | All 14,946,736 score obligations, including stage eligibility, retained addresses, physical numerators, archived quotes, prices and covered score ranges | All 632 rows and all 14,946,736 scores |
| [Fee packets](check_spaced_fee_packets.py) | Principal and both variation charges from the packed fee words, fee continuity, directed error rates, and the head and tail sums | All 110,066 packets in all 632 rows |
| [Final integer comparisons](check.py) | The input budget and seed readouts against the source data, square charges, gross and reserve calculations, and the common count divisor | All 632 rows |

Recurrence ranges use `--from-stage START --through STOP`. The quote and
fee tools accept a repeatable `--row LOWER_SCORE`. Leaving out these
options requests a complete replay. The [numerical replay receipt](../../../audit/source_replay/numerical-replay.json) records the complete audit runs.

The ordinary prefix starts from an authenticated state at cutoff
$2^{13}$, whose physical enclosure is established in the proof.
The prefix supplies the state at cutoff $2^{14}$ for the main
recurrence. The later coefficient table and the reciprocal-prime
estimates give the directed analytic inputs. The arithmetic checkers
verify the recurrence, its use in each quote, and the funding from those
bounds.

## Provenance

`spaced-six-rows.tsv` transcribes `generated/spaced/SpacedSixBudgets.lean`
(SHA-256 `49aebe63f908bf05d7c7a694fc5d8c0d06d61ce277b107176241ab572ca531a3`).
`d9-bands.tsv` transcribes the active list in
`OppermannP2/Analytic/HeadTail/HeadTailFiniteBridgeAudit.lean`
(SHA-256 `578162452fccc64978da6c4b1fe4d767583faa7a55910c642d3f9be6a2f88891`).
The band starting at score 1968 uses the grouped D8 refund in the active
proof. `SHA256SUMS` identifies the portable inputs and code.
