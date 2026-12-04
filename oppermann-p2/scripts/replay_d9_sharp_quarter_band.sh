#!/usr/bin/env bash
set -euo pipefail

project="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$project"
profile="$(cd "${1:?Pass the directory with the checked ordinary Rosser profiles}" && pwd)"
shift
if [[ $# -eq 0 ]]; then
  printf 'Pass one or more generated band tags after the profile directory.\n' >&2
  exit 2
fi
export OPPERMANN_SHARP_PROFILES="$profile"
export OPPERMANN_SHARP_DEPS="${LEAN_PATH:-}"

lake env bash -c '
  set -euo pipefail
  export LEAN_PATH="$OPPERMANN_SHARP_PROFILES:$OPPERMANN_SHARP_DEPS:$LEAN_PATH"
  lib=.lake/build/lib/lean
  check_module() {
    local module="$1"
    mkdir -p "$(dirname "$lib/$module.olean")"
    printf "Checking %s\n" "$module"
    lean -j1 -M10000 -o "$lib/$module.olean" "$module.lean"
  }
  for tag in "$@"; do
    if [[ ! "$tag" =~ ^[0-9]+[A-Za-z0-9]*$ ]]; then
      printf "Invalid Lean band tag %s\n" "$tag" >&2
      exit 2
    fi
    pair_source="OppermannP2/Analytic/D9WeightedPairs$tag"
    if [[ -d "$pair_source" ]]; then
      check_module OppermannP2/Analytic/D9TerminalAnalyticRefund
      check_module OppermannP2/Analytic/D9TerminalAnalyticPairHigh
      check_module "$pair_source/Data"
      for part in "$pair_source"/Checked*.lean; do
        check_module "${part%.lean}"
      done
    fi
    for name in D9CoarseLevels D9TerminalNumbers D9WeightedPairs D9CoarseProfiles BrunPowerRegistry \
                D9PackedPowerBank D9WeightedLedger D9WeightedLedgerHeight D9WeightedBand; do
      check_module "OppermannP2/Analytic/$name$tag"
    done
    theorem="OppermannP2.D9Terminal.H$tag.weighted_verified_band"
    audit="$(printf "import OppermannP2.Analytic.D9WeightedBand%s\n#print axioms %s\n" "$tag" "$theorem" |
      lean -j1 -M10000 --stdin)"
    printf "%s\n" "$audit"
    printf -v expected "\047%s\047 depends on axioms: [propext, Classical.choice, Quot.sound]" "$theorem"
    normalized="$(printf "%s" "$audit" | tr "\n" " " | tr -s " ")"
    [[ "$normalized" == "$expected" ]]
  done
' bash "$@"
