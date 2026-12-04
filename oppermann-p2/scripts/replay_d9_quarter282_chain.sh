#!/usr/bin/env bash
set -euo pipefail

project="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$project"
profiles="${1:?Pass the directory for the ordinary cutoff-282 profile replay}"
shift
if [[ $# -eq 0 ]]; then
  printf 'Pass one or more archived band heights after the profiles directory.\n' >&2
  exit 2
fi
profiles="$(cd "$profiles" && pwd)"
export OPPERMANN_Q282_AUDIT_PROFILES="$profiles"
export OPPERMANN_Q282_AUDIT_DEPS="${LEAN_PATH:-}"

audit="$(mktemp "${TMPDIR:-/tmp}/quarter282-audit.XXXXXX")"
trap 'rm "$audit"' EXIT

for height in "$@"; do
  archive="data/d9-dual-quarter282/$height"
  if [[ ! "$height" =~ ^[0-9]+$ || ! -f "$archive/endpoints.json" ]]; then
    printf 'No archived cutoff-282 band at height %s\n' "$height" >&2
    exit 2
  fi
  theorem="OppermannP2.D9Terminal.H$height.verified_score"
  expected="'$theorem' depends on axioms: [propext, Classical.choice, Quot.sound]"
  if [[ -s "$archive/audit.log" && -s "$archive/checksums.sha256" &&
        -s ".lake/build/lib/lean/OppermannP2/Analytic/D9CoarseVerified$height.olean" ]] &&
     rg -Fxq "$expected" "$archive/audit.log" &&
     shasum -c "$archive/checksums.sha256" >/dev/null; then
    printf 'Reusing the checked audit at height %s\n' "$height"
    continue
  fi

  {
    bash scripts/replay_d9_quarter282_band.sh "$profiles" "$height" || exit "$?"
    printf 'import OppermannP2.Analytic.D9CoarseVerified%s\n#print axioms %s\n' "$height" "$theorem" |
      lake env bash -c '
        export LEAN_PATH="$OPPERMANN_Q282_AUDIT_PROFILES:$OPPERMANN_Q282_AUDIT_DEPS:${LEAN_PATH:-}"
        lean -j1 -M10000 --stdin
      '
  } | tee "$audit"
  rg -Fxq "$expected" "$audit"
  cp "$audit" "$archive/audit.log"
  shasum -a 256 "$archive"/{endpoints.json,levels.bin,methods.tsv.gz,refund-rows.tsv,checked-fast-budget.json} \
    "data/d9-coarse-$height.runs.tsv" \
    OppermannP2/Analytic/{D9CoarseVerified,D9QuarterPairs,D9RunTableDual,D9TerminalNumbers}"$height".lean \
    > "$archive/checksums.sha256"
  shasum -c "$archive/checksums.sha256"
done
