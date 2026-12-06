# The 128 ordinary stages before SpacedSix stage zero

From this directory run the following command. Set `lean_root` to the
Lean replay directory that contains `spaced-assets.sha256`.

```sh
python3 check_spaced_prefix.py "$lean_root/generated/spaced-inputs"
```

The checker starts from the two frozen ordinary columns for the prime
cutoff \(2^{13}\). The bundled compressed file `spaced-wheel-1664.bin.gz`
contains the archived `hard-30030-split-1664.bin` bytes. The latter is the
wheel starter `HalfTerminalSharedWheel.Split.hardWords` used by
`SplitHardBlock0000To0016`. Its physical mass bound is
`SplitWheelHardCertificate.splitWheelHardTable`. The checker pins the
uncompressed starter by SHA-256 and does not redo the wheel's physical
mass estimate or the earlier sieve within the wheel starter.

The 128 transitions in this check advance the prime cutoff from \(2^{13}\)
to \(2^{14}\). The checker enumerates the primes and assigns each to the
smallest integer score \(v\) satisfying \(p^{128}\le 2^v\). Within each
group it expands \(\prod_p(p+t)\) as an integer polynomial. The coefficient
of \(t^j\), divided by \(\prod_p p\), is the order-\(j\) elementary
symmetric sum of the reciprocals. Integer cross-multiplication checks
every applicable lower and upper coefficient in the candidate table.

For each physical address, the checker independently updates both
ordinary columns using the legal alternating truncations and outward
integer rounding. Every eighth state is compared with the corresponding
frozen `shared-hard` checkpoint. The final checkpoint is also compared
with the ordinary columns of the SpacedSix stage-zero frame. To check a
single committed block, use for example `--from-checkpoint 120 --through
128`. The reduced run starts from the named checkpoint. A check from the
wheel starter through stage 128 covers all 128 transitions.
