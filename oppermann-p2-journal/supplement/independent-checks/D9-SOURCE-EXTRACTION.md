# Source-linked D9 margin replay

These tables reproduce the final arithmetic comparisons for the bands listed below from the active proof. Use Python 3.10 or newer. All computations use integers or exact fractions. The tables take the source's analytic reserves and verified input bounds as given. In particular, this replay checks neither the spatial A8 derivation nor the full D3 lane table.

```sh
python3 -B replay_d9_band12.py d9-band12-formulas.tsv
python3 -B replay_d9_shared_chords.py d9-active-shared-chords.tsv
python3 -B replay_d9_literal_envelopes.py d9-active-literal-envelopes.tsv
python3 -B replay_d9_integer_endpoints.py d9-active-integer-endpoints.tsv
python3 -B replay_d9_scaled_endpoints.py d9-active-scaled-endpoints.tsv
```

| Bands | Quantity replayed | Number of comparisons |
|---|---|---:|
| 12 | Fixed gross, physical mark, physical refund and signed chord on each parity | 8 |
| 30–31 | Growing gross, physical mark envelope, global affine physical refund, local analytic mark chord and global analytic refund chord | 94 |
| 33–53, 81–86 | Literal endpoints of the concave envelope on each panel | 230 |
| 87–92 | Integer endpoint arithmetic with input words read from D3 | 22 |
| 93–105 | Integer endpoint or direct per-height arithmetic with input words read from D3 | 67 |

Band 12 is read directly from `PhysicalGross`, `PhysicalMark`, `PhysicalPair`, `Endpoint` and `SignedEndpoints` in `AdaptiveD9CompactBand2000Through2008`. The after-slack minimum is 22,364,381 at quarter score 2007.

Bands 30–31 use the growing gross bounds in `PhysicalGross`, `PhysicalTail` and `PaidReceipts`, and `MarkerChord` for the local analytic term. The global physical and analytic refund inputs are `AffineRefund`, `RefundChord` and `RefundEndpoints` or `RefundVerified`. The script checks the pre-slack theorem floor on every score, then subtracts the two active slacks. The exact minima after flooring and charging both slacks are 1,207,921,187 and 435,177,898.

The literal-envelope checker verifies both listed endpoints against the reserve used for that panel. Height panels in this family use a factor of four when converting to quarter score. The single-score endpoint at 2482 supplies both endpoint checks.

The integer checkers apply `initialWord(J,Y)=⌊2^43(3Y−J)/Y⌋` before forming `⌊rough*initialWord/2^43⌋`, then subtract harmonic, spatial, top and square and add refund. For the files with an explicit integer endpoint equality, the extractor checks equality against the declared result. Direct `positive_height` declarations in the 901–925 range state positivity without a right-hand integer. The special first-height equality at 901 is also checked.

Source extraction accepts the active `OppermannP2/Analytic` directory, with the band-12 subdirectory supplied separately. For literal envelopes pass `d9-bands.tsv --lean /path/to/Analytic`. For the integer extractors pass `/path/to/Analytic --lanes /path/to/d3-high.lanes`. Each command can use `--export PATH` to write its table. The latter two extractors read only referenced addresses from the flat little-endian D3 file. It stores successive cutoffs starting with 212, upper then lower, with 28,913 words per lane. The final TSV files suffice for the arithmetic checks above.

The older band-12 parity archive used different left endpoint costs. The two rows in `d9-band12-formulas.tsv` and their eight results in `d9-band12-margins.tsv` are the record for the active proof. The historical parity file remains a record of the older analysis.

For bands 106–118, run `check_d9_height.py`. It uses the linked wide-band comparisons, the two edge comparisons and the raised-cofactor or fixed-budget comparisons. The script validates the exact stated integer value wherever one is given. The top and rough contributions are reconstructed from the referenced D3 words in `d9-height-inputs.tsv`.

For bands 119–125 and 126–181, run `check_d9_middle.py` and
`check_d9_terminal.py` respectively. Their compressed portable inputs contain
only the referenced D3/A8 words, plus the numerical inputs for the active
comparison path. Both reproduce the stated harmonic and pair subgroup
totals. The terminal checker also evaluates the exact D6/D7 rectangle charges
for the 53 bands with individual rectangle choices, and uses the active
aggregated spatial constants for bands 126–128. The middle checker prices the
gross, cofactor and square terms against the recorded spatial cap. At band
122 the active upper cap gives a final margin of one fixed-point unit.

To regenerate those portable inputs from the flat archives and the hydrated
proof source, use the commands below. The Python standard library suffices
for portable verification. Source extraction also calls `zstd` when its
A8 snapshots are compressed.

```sh
python3 -B check_d9_height.py --project "$lean_root" --lanes "$d3_lanes" --input /tmp/d9-height-inputs.tsv
python3 -B check_d9_middle.py --project "$lean_root" --lanes "$d3_lanes" --a8 "$a8_snapshots" --input /tmp/d9-middle-inputs.json.gz
python3 -B check_d9_terminal.py --project "$lean_root" --lanes "$d3_lanes" --a8 "$a8_snapshots" --input /tmp/d9-terminal-inputs.json.gz
```

The extracted cofactor and A8 words are treated as given numerical inputs.
Rebuilding the full D3 cofactor and A8 sieves and rederiving the analytic
inequalities are separate layers of the proof.
