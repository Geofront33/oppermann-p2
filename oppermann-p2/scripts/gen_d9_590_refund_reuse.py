#!/usr/bin/env python3
"""Regenerate the four checked D9 windows using H590's fixed refund."""

import json
from pathlib import Path
import subprocess
import sys

from gen_d9_cutoff333_band import write_source
from gen_terminal_bands import ANALYTIC


CASES = ((2362, "590HalfReuse"), (2364, "591Reuse"),
         (2366, "591HalfReuse"), (2368, "592Reuse"))


def refund_source(tag, trim, refund):
    min_j = 2361 + trim - 1153
    return f"""import OppermannP2.Analytic.D9WeightedRefund590Reuse

namespace OppermannP2.D9Terminal.H{tag}

open Finset LegendreP2 SievePointwise
open HalfTable (scale halfTableVolume)
open DyadicPrimeMass (boundary)

theorem refund2360 {{n A J : ℕ}} (large : 2^48≤n) (one : 1≤A) (side : A=n^2 ∨ A=n*(n+1))
    (height : 2^2360≤((n+1)^2-1)^4) (past : {min_j}≤J) :
    ({refund}:ℝ)*{trim}*halfTableVolume n 256 ≤
      (scale:ℝ)*∑ m∈halfSupport n A (boundary 256),halfTent n A m*refund J {trim} m := by
  have here := H590Analytic.refund2360_reuse (Y:={trim}) large one side height (by omega : 2361+{trim}≤J+1153)
  simpa only [show 77062170577*1153/{trim} = ({refund}:ℕ) by decide,Nat.cast_ofNat] using here

end OppermannP2.D9Terminal.H{tag}
"""


def main():
    scripts = Path(__file__).resolve().parent
    data = ANALYTIC.parents[1] / "data/d9-dual-quarter282/scouting/sharp-weighted"
    for score, tag in CASES:
        receipts = data / f"right-extension{score}-reuse"
        readout = receipts / f"checked-profile-{score}.json"
        endpoint_path = receipts / "common-physical-endpoints.json"
        endpoints = json.loads(endpoint_path.read_text())
        trim = endpoints["y"]
        refund = 77062170577 * 1153 // trim
        if endpoints["F"] != refund:
            raise ValueError(f"Incorrect H590 refund at score {score}")
        subprocess.run([sys.executable, "-B", scripts / "gen_d9_weighted_opening_readouts.py",
                        receipts, readout, "--stop-score", str(endpoints["stop"]), "--tag", tag], check=True)
        subprocess.run([sys.executable, "-B", scripts / "gen_d9_weighted_opening_ledger.py",
                        receipts, readout, "--tag", tag, "--only-ledger"], check=True)
        write_source(ANALYTIC / f"D9WeightedPairs{tag}.lean", refund_source(tag, trim, refund))
        subprocess.run([sys.executable, "-B", scripts / "gen_d9_sharp_quarter_band.py",
                        readout, endpoint_path, tag, str(endpoints["stop"])], check=True)


if __name__ == "__main__":
    main()
