# Shared finite-sieve recurrence check

The verifier uses Python 3.9 or later and the standard library. Run the
following command from this directory. Set `lean_root` to the directory
containing `spaced-assets.sha256` and `generated/spaced-inputs` in the
Lean replay.

```sh
python3 check_spaced_recurrence.py \
  "$lean_root/generated/spaced-inputs/spacing6" spaced-group-candidates.tsv
```

The command checks stages 1 through 2400. The input files come from
`oppermann-spaced-runtime.tar.zst`, described in the Lean repository's
`SPACED-REPLAY.md`. The script authenticates each frame and retention
mask against the trusted `spaced-assets.sha256`. Pass `--manifest PATH`
if the manifest is in another directory. A partial check, such as
`--from-stage 1120 --through 1122`, starts from the preceding frozen
checkpoint.

Each frame has 34,048 physical addresses, two signed ordinary columns,
six signed marked columns and six arrays of 16-bit offer codes. The
checker independently recomputes the two ordinary columns at every
address, including sign flips, legal cutoffs and directed coefficient
rounding. For each retained marked address it decodes the offer and
evaluates the corresponding ordinary fallback, signed truncation,
two-hit offer or affine translation. Reads of nonretained addresses
use the ordinary fallback. Retained cells must satisfy the lane's lower address bound and, from stage
2 onward, the spacing-six rule. The two-hit offer uses the certified
occupancy bound 34. The checker
requires equality for the ordinary words and checks that each computed
marked offer lies at or below the frozen upper bound.

The stage-zero ordinary columns are the checked endpoint at absolute
stage 128, corresponding to the prime cutoff \(2^{14}\). In Lean this
is the endpoint of `SplitHardBlock0112To0128`, identified with the raw
seed in `AuditPromotedSeed`. This checker fixes that input by SHA-256
and starts from its two ordinary columns. First-step marked words are
formed directly from those columns.

`spaced-group-candidates.tsv` is the archived coefficient candidate
table from `oppermann-five-verified-group-candidates.tsv`. The script
pins its checksum, checks the stage layout and intersects the
high-stage coefficient entries with the refined rational bounds, using
the degree-three and degree-four logarithm polynomials. The seed
bound and the association of the archived coefficient enclosures with
the actual prime groups are supplied by the Lean proofs. The recurrence
check ends at the frozen state bounds. The separate finite-sieve checks
cover the physical readouts, row fees and final margins.
