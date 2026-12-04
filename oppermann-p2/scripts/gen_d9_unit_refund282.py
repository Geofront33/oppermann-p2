#!/usr/bin/env python3
"""Emit short kernel checks for archived unit-score refunds on the Z282 bank."""

import argparse
import json
import mmap
from pathlib import Path

from gen_d9_cutoff333_band import write_source
from gen_terminal_bands import ANALYTIC, PROJECT, Q, WIDTH, ceil, prime_mass_prefix


def scan_rows(lanes, a, y, last):
    """Recover the nonzero prefixes and exact integer row totals."""
    offset = 2*(14432-a)+16
    j = a+1
    cap = min((WIDTH-1-offset)//4, j-y-1)
    ratio = 27**4
    mass = prime_mass_prefix(212)
    for v in range(283, last+1):
        off = 4*ceil(offset, 4)+(2*(v-212)+1)*WIDTH
        left = mass[v]-mass[v-1]
        total = count = 0
        for w in range(v, cap-v+1):
            err = lanes[off+4*(v+w)]
            if err >= Q:
                continue
            right = max(0, left-1) if w == v else mass[w]-mass[w-1]
            amount = (left*right*(Q-err)*282*ratio*(j-y-v-w)
                      // (Q**2*v*(ratio+11)*y*(2 if w == v else 1)))
            if amount:
                count = w-v+1
                total += amount
        yield count, total


def emit_refs(h, y, reads):
    lines = [f"""import OppermannP2.Analytic.D9UnitPairs282

/-! Unit-score refunded mass from the shared Z282 bank. -/

namespace OppermannP2.D9Terminal.H{h}

open Finset SievePointwise FineD9
open HalfTable (scale halfTableVolume)
open LegendreP2.DyadicPrimeMass (boundary)
open UnitPairs282

set_option Elab.async false
set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000"""]
    for a, rows in reads.items():
        J = a+1
        cap = min((WIDTH-1-(2*(14432-a)+16))//4, J-y-1)-2*283+1
        counts = ", ".join(str(count) for count, _ in rows)
        fn = f"selected{a}"
        lines.append(f"""private def prefix{a} (i : ℕ) : ℕ := #[{counts}][i]?.getD 0

private def {fn} (i : ℕ) : ℕ := rowCredit {a} {J} {y} (min {cap} (prefix{a} i)) i""")
        total = 0
        prior = "(by simp only [Ico_self,sum_empty])"
        for start in range(0, len(rows), 4):
            num = min(4,len(rows)-start)
            chunk = sum(amount for _, amount in rows[start:start+num])
            lines.append(f"""private theorem chunk{a}_{start} : ((List.range' {start} {num}).map {fn}).sum={chunk} := by
  decide +kernel

private theorem paid{a}_{start+num} : (∑ i∈Ico 0 {start+num},{fn} i)={total+chunk} :=
  @append_credit {fn} 0 {start} {num} {total} {chunk} (by decide) {prior} chunk{a}_{start}""")
            total += chunk
            prior = f"paid{a}_{start+num}"
        lines.append(f"""theorem refund{a} {{n A J : ℕ}} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^{a}≤((n+1)^2-1)^4) (higher : {J}≤J) :
    ({total}:ℝ)*{y}*halfTableVolume n 282 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 282),halfTent n A m*refund (J:ℝ) {y} m :=
  @refund_from_read n A {a} {J} J {y} {cap} {total} hn hA height
    (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le {a} {J} {y} {cap} prefix{a}
      change (∑ i∈Ico 0 102,{fn} i) ≤ _ at bound
      rwa [{prior}] at bound)

#print axioms refund{a}""")
    lines.append(f"end OppermannP2.D9Terminal.H{h}")
    return "\n\n".join(lines)+"\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("height", type=int)
    parser.add_argument("--lanes", type=Path, help="rebuild the archived row-prefix quotes from the D3 lanes")
    args = parser.parse_args()
    h = args.height
    archive = PROJECT / "data/d9-dual-quarter282" / str(h)
    data = json.loads((archive / "endpoints.json").read_text())
    y, n_rows = data["trim"], data["pair_rows"]
    refunds = {p["refund_score"]: p["refund"] for p in data["panels"]}
    path = archive / "refund-rows.tsv"
    if args.lanes:
        with args.lanes.open("rb") as f, mmap.mmap(f.fileno(),0,access=mmap.ACCESS_READ) as table:
            with memoryview(table).cast("Q") as lanes:
                reads = {a: list(scan_rows(lanes, a, y, data["bank_last"])) for a in refunds}
        write_source(path, "".join(f"{a}\t{i}\t{cols}\t{refund}\n"
                                   for a, rows in reads.items() for i, (cols, refund) in enumerate(rows)))
    reads = {a: [] for a in refunds}
    for line in path.read_text().splitlines():
        a, i, cols, refund = map(int, line.split())
        if i != len(reads[a]):
            raise ValueError(f"unexpected row {i} for A={a}")
        reads[a].append((cols, refund))
    for a, rows in reads.items():
        if len(rows) != n_rows or sum(amt for _, amt in rows) != refunds[a]:
            raise ValueError(f"the archived row totals do not match A={a}")
    write_source(ANALYTIC / f"D9QuarterPairs{h}.lean", emit_refs(h, y, reads))


if __name__ == "__main__":
    main()
