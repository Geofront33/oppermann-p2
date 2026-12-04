#!/usr/bin/env bash
set -euo pipefail

project="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$project"
profiles="${1:?Pass the directory for the cutoff-333 profile replay}"
height="${2:-824}"
if [[ ! "$height" =~ ^[0-9]+$ || ! -f "data/d9-wide/$height/endpoints.json" ]]; then
  printf 'No archived cutoff-333 band at height %s\n' "$height" >&2
  exit 2
fi
mkdir -p "$profiles"
profiles="$(cd "$profiles" && pwd)"
export OPPERMANN_D9_333_PROFILES="$profiles"
export OPPERMANN_D9_333_HEIGHT="$height"
export OPPERMANN_D9_333_DEPENDENCIES="${LEAN_PATH:-}"

lake env bash -s <<'REPLAY'
set -euo pipefail
profiles="$OPPERMANN_D9_333_PROFILES"
height="$OPPERMANN_D9_333_HEIGHT"
export LEAN_PATH="$profiles:$OPPERMANN_D9_333_DEPENDENCIES:${LEAN_PATH:-}"
lib=.lake/build/lib/lean

check() {
  local path="$1"
  local source="$path.lean" object="$lib/$path.olean"
  if [[ ! -s "$object" || "$source" -nt "$object" ]]; then
    printf 'Checking %s\n' "$path"
    lean -j1 -M10000 -o "$object" "$source"
  fi
}

check OppermannP2/HalfTableHighD3Stages/TerminalCutoff333
python3 -B scripts/check_d9_coarse_profiles.py "$profiles" --score 333 --compact --memory 10000

profile=CoarseProfileReplay/CompactWidth1932Cutoff333
if [[ ! -s "$profiles/$profile.olean" ]]; then
  python3 -B scripts/gen_d9_coarse_profile_prefix.py "$profiles" --width 1932 \
    --cutoff 333 --through 333 --compact --checked-terminal
  lean -j1 -M10000 --root "$profiles" -o "$profiles/$profile.olean" "$profiles/$profile.lean"
fi
if [[ ! -s "OppermannP2/Analytic/D9RunTable$height.lean" ]]; then
  python3 -B scripts/gen_d9_cutoff333_band.py "$profiles/CoarseProfileReplay" --height "$height"
  python3 -B scripts/gen_d9_run_table.py "$height" --registry "$height" --batch-marks 24 --fast-from-part 0
fi

for module in D9CoarseLevels D9CoarseProfiles BrunPowerRegistry D9PackedPowerBank \
              D9TerminalNumbers D9TerminalPairs D9RunTableBase D9RunTableFast; do
  check "OppermannP2/Analytic/$module$height"
done
part=0
while [[ -f "OppermannP2/Analytic/D9RunTable${height}P$part.lean" ]]; do
  check "OppermannP2/Analytic/D9RunTable${height}P$part"
  part=$((part+1))
done
check "OppermannP2/Analytic/D9RunTable$height"
if rg -Fxq 'import OppermannP2.Analytic.D9HeightEnvelopeRange' "OppermannP2/Analytic/D9CoarseVerified$height.lean"; then
  check OppermannP2/Analytic/D9HeightEnvelopeRange
fi
if rg -Fxq "import OppermannP2.Analytic.D9RunTableDual$height" "OppermannP2/Analytic/D9CoarseVerified$height.lean"; then
  for module in D9DualComponentDecay D9DualHeightEnvelope D9RunDualWords D9RunDualPricing D9RunDualReceipts; do
    check "OppermannP2/Analytic/$module"
  done
  check "OppermannP2/Analytic/D9RunTableDual$height"
fi
check "OppermannP2/Analytic/D9CoarseVerified$height"
REPLAY
