#!/usr/bin/env bash
set -euo pipefail

project="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$project"
profile="$(cd "${1:?Pass the directory holding the checked ordinary cutoff-282 channels}" && pwd)"
export OPPERMANN_EARLY_PROFILE="$profile"
export OPPERMANN_EARLY_DEPS="${LEAN_PATH:-}"

python3 -B scripts/gen_d9_coarse_profile_prefix.py "$profile" --width 1932 --cutoff 256 --through 282
lake env bash -c '
  set -eu
  export LEAN_PATH="$OPPERMANN_EARLY_PROFILE:$OPPERMANN_EARLY_DEPS:$LEAN_PATH"
  lib=.lake/build/lib/lean
  module="$OPPERMANN_EARLY_PROFILE/CoarseProfileReplay/Width1932Cutoff256"
  lean -j1 -M10000 --root "$OPPERMANN_EARLY_PROFILE" -o "$module.olean" "$module.lean"
  for f in OppermannP2/Analytic/D9CoarseWeightedGeometry \
           OppermannP2/HalfTableHighD3Stages/{TerminalCutoff256,D9UnitBankEarlyPart1,D9UnitBankEarlyPart0,D9UnitBankEarly} \
           OppermannP2/Analytic/{D9UnitPairsEarly,D9WeightedPairs620,D9CoarseLevels620,D9TerminalNumbers620,D9CoarseProfiles620} \
           OppermannP2/Analytic/{BrunPowerRegistry620,D9PackedPowerBank620,D9WeightedLedger620,D9WeightedVerified620} \
           OppermannP2/Analytic/{D9CoarseWeightedHeightBudget,D9CoarseWeightedHeightRectangles,D9CoarseWeightedHeight} \
           OppermannP2/Analytic/{D9WeightedLedgerHeight620,D9WeightedBand620}; do
    printf "Checking %s\n" "$f"
    lean -j1 -M10000 -o "$lib/$f.olean" "$f.lean"
  done
'
