#!/usr/bin/env bash
set -euo pipefail

project="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$project"
profiles="${1:?Pass the directory for the ordinary cutoff-282 profile replay}"
height="${2:-738}"
if [[ ! "$height" =~ ^[0-9]+$ || ! -f "data/d9-dual-quarter282/$height/endpoints.json" ]]; then
  printf 'No archived cutoff-282 band at height %s\n' "$height" >&2
  exit 2
fi
mkdir -p "$profiles"
export OPPERMANN_QUARTER_PROFILES="$(cd "$profiles" && pwd)"
export OPPERMANN_QUARTER_HEIGHT="$height"
export OPPERMANN_QUARTER_DEPS="${LEAN_PATH:-}"

lake env bash -s <<'REPLAY'
set -euo pipefail
height="$OPPERMANN_QUARTER_HEIGHT"
profiles="$OPPERMANN_QUARTER_PROFILES"
export LEAN_PATH="$profiles:$OPPERMANN_QUARTER_DEPS:${LEAN_PATH:-}"
lib=.lake/build/lib/lean

check() {
  local path="$1"
  local source="$path.lean" object="$lib/$path.olean"
  if [[ ! -s "$object" || "$source" -nt "$object" ]]; then
    printf 'Checking %s\n' "$path"
    lean -j1 -M10000 -o "$object" "$source"
  fi
}

for module in TerminalCutoff282 D9UnitBank282Part{0..3} D9UnitBank282; do
  check "OppermannP2/HalfTableHighD3Stages/$module"
done
python3 -B scripts/check_d9_coarse_profiles.py "$profiles" --score 282 --memory 10000
profile=CoarseProfileReplay/Width1932Cutoff282
if [[ ! -s "$profiles/$profile.olean" ]]; then
  python3 -B scripts/gen_d9_coarse_profile_prefix.py "$profiles" --width 1932 \
    --cutoff 282 --through 282 --checked-terminal
  lean -j1 -M10000 --root "$profiles" -o "$profiles/$profile.olean" "$profiles/$profile.lean"
fi

python3 -B scripts/gen_d9_quarter282_band.py "$height" "$profiles/CoarseProfileReplay"
python3 -B scripts/gen_d9_run_table.py "$height" --registry "$height" --batch-marks 24 --fast-from-part 0
python3 -B scripts/gen_d9_unit_refund282.py "$height"
python3 -B scripts/gen_d9_quarter282_verified.py "$height"

for module in D9UnitPairRefund D9UnitPairs282 D9QuarterReadouts \
              D9DualComponentDecay D9DualHeightEnvelope D9RunDualWords D9RunDualPricing D9RunDualReceipts \
              D9RunDualQuarterPrice D9RunDualQuarterPricing D9DualQuarterEnvelope D9RunDualQuarterReceipts; do
  check "OppermannP2/Analytic/$module"
done
for module in D9CoarseLevels D9CoarseProfiles BrunPowerRegistry D9PackedPowerBank \
              D9TerminalNumbers D9QuarterPairs D9RunTableBase D9RunTableFast; do
  check "OppermannP2/Analytic/$module$height"
done
part=0
while [[ -f "OppermannP2/Analytic/D9RunTable${height}P$part.lean" ]]; do
  check "OppermannP2/Analytic/D9RunTable${height}P$part"
  part=$((part+1))
done
for module in D9RunTable D9RunTableDual D9CoarseVerified; do
  check "OppermannP2/Analytic/$module$height"
done
REPLAY
