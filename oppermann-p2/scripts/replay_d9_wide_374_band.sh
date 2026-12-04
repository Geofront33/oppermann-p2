#!/usr/bin/env bash
set -euo pipefail

root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$root"
height="${1:?Usage: replay_d9_wide_374_band.sh HEIGHT|956-edge|971-edge|986-edge [--force]}"
force="${2:-}"
if [[ "$force" != "" && "$force" != "--force" ]]; then
  echo "Usage: replay_d9_wide_374_band.sh HEIGHT|956-edge|971-edge|986-edge [--force]" >&2
  exit 2
fi
if [[ "$height" == "956-edge" || "$height" == "971-edge" || "$height" == "986-edge" ]]; then
  shasum -a 256 -c "data/d9-wide/$height/generated.sha256"
else
  python3 scripts/gen_d9_wide_374_band.py "$height" --check
  OPPERMANN_D9_REPLAY_BANK="$(python3 -c 'import json, sys; print(json.load(open(sys.argv[1])).get("physical_bank", "926Wide"))' "data/d9-wide/$height/certificate.json")"
  export OPPERMANN_D9_REPLAY_BANK
fi
export OPPERMANN_D9_REPLAY_HEIGHT="$height"
export OPPERMANN_D9_REPLAY_FORCE="$force"

"${OPPERMANN_D9_LAKE:-lake}" env bash <<'REPLAY'
set -euo pipefail
height="$OPPERMANN_D9_REPLAY_HEIGHT"
artifact="${height}Wide"
if [[ -n "${OPPERMANN_D9_LEAN_PATH:-}" ]]; then
  export LEAN_PATH="$OPPERMANN_D9_LEAN_PATH${LEAN_PATH:+:$LEAN_PATH}"
fi
source_dir=OppermannP2/Analytic
object_dir=.lake/build/lib/lean/OppermannP2/Analytic
mkdir -p "$object_dir"

check() {
  local module="$1" source="$source_dir/$1.lean" object="$object_dir/$1.olean"
  if [[ -z "$OPPERMANN_D9_REPLAY_FORCE" && -s "$object" && "$object" -nt "$source" ]]; then
    printf 'Already checked %s\n' "$module"
  else
    printf 'Checking %s\n' "$module"
    lean -M 10000 -j 1 -o "$object" "$source"
  fi
}

check_power_bank() (
  module="D9PackedPowerBank$artifact"
  source="$source_dir/$module.lean"
  object="$object_dir/$module.olean"
  mode="${OPPERMANN_D9_SEQUENTIAL_POWERS:-auto}"
  if [[ -z "$OPPERMANN_D9_REPLAY_FORCE" && -s "$object" && "$object" -nt "$source" ]]; then
    check "$module"
    exit
  fi
  if [[ "$mode" != "1" && ( "$mode" != "auto" || "$height" -lt 1048 ) ]]; then
    check "$module"
    exit
  fi
  scratch="$(mktemp -d "${TMPDIR:-/tmp}/d9-power-bank-XXXXXX")"
  trap 'rm -rf "$scratch"' EXIT
  mkdir -p "$scratch/$source_dir"
  revised="$scratch/$source_dir/$module.lean"
  checked="$scratch/$source_dir/$module.olean"
  printf 'Checking %s with sequential slices\n' "$module"
  if check D9PackedPowerSequential &&
    python3 -B scripts/gen_d9_wide_374_band.py "$height" --check --packed-sequential-out "$revised" &&
    lean -M 10000 -j 1 --root "$scratch" -o "$checked" "$revised"; then
    mv "$checked" "$object"
  else
    printf 'Retrying %s with indexed slices\n' "$module"
    check "$module"
  fi
)

if [[ "$height" == "956-edge" || "$height" == "971-edge" || "$height" == "986-edge" ]]; then
  edge_height="${height%-edge}"
  check "D9FineRefund$edge_height"
  check "D9CoarseVerified${edge_height}Edge"
  exit
fi

check "D9CoarseLevels$artifact"
check "D9CoarseProfiles$artifact"
check "BrunPowerRegistry$artifact"
check "D9TerminalNumbers$artifact"
check "D9TerminalPairsBank$OPPERMANN_D9_REPLAY_BANK"
check "D9TerminalPairs$artifact"
check_power_bank
check "D9RunTableBase$artifact"
check "D9RunTableFast$artifact"

part=0
while [[ -f "$source_dir/D9RunTable${artifact}P$part.lean" ]]; do
  check "D9RunTable${artifact}P$part"
  part=$((part+1))
done

check "D9RunTable$artifact"
check "D9CoarseVerified$artifact"
check "D9CoarseScaled$artifact"
REPLAY
