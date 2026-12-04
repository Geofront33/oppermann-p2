#!/usr/bin/env python3
"""Generate the four exact, blockwise readouts for the common 2260 refund chord."""

import json
from pathlib import Path
import sys

PROJECT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(PROJECT))

from scripts.gen_d9_shared2260_core import ANALYTIC, ARCHIVE, MODULE, OLD, replace, write


def main():
    inputs = json.loads((ARCHIVE / "common/endpoint-parts.json").read_text())
    parts = {int(a): rows for a, rows in inputs["analytic_endpoint_parts"].items()}
    coordinates = {2260:(0,0), 2261:(1,0), 2292:(0,16), 2291:(1,15)}
    indices = [(p, q) for p, q, _ in parts[2260]]
    assert len(indices) == 441
    for a, values in parts.items():
        assert [(p,q) for p,q,_ in values] == indices
        assert sum(w for _,_,w in values) * (1104 + (a - 2260)//2) == inputs["analytic_endpoints"][str(a)]
    stock = (ANALYTIC / OLD / "EndpointComputations.lean").read_text()
    raw = stock[stock.index("private def rawPairWord"):stock.index("theorem markedEndpoint_whole")]
    whole = stock[stock.index("theorem pairEndpoint_whole"):stock.index("theorem markedEndpoint_split")]
    split = stock[stock.index("theorem pairEndpoint_split"):stock.index("#print axioms fastMarked_eq")]
    write("RefundEndpointComputations", [f"{MODULE}.RefundChord"], "open Finset BrunBudget\n\nnoncomputable section\n\n" +
          replace(raw+whole+split, {413:441,232:233}) + "\nend\n")

    thickness = 16
    starts = list(range(0, len(indices), thickness))
    for start in starts:
        width = min(thickness,len(indices)-start)
        checks = []
        for a, (parity, ordinal) in coordinates.items():
            word = sum(w for _,_,w in parts[a][start:start+width])
            checks.append(f"theorem refund{a}_{start} :\n"
                          f"    pairEndpointPart ⟨{parity},by decide⟩ ⟨{ordinal},by decide⟩ {start} {width} = "
                          f"({word}:ℤ) := by decide +kernel")
        write(f"RefundEndpoint{start}", [f"{MODULE}.RefundEndpointComputations"], "\n\n".join(checks))

    body = "open AdaptiveD9BandAxes\n\nnoncomputable section\n\n"
    for a, (parity, ordinal) in coordinates.items():
        total = sum(w for _,_,w in parts[a])
        body += f"private theorem refund{a} : analyticPairWord ⟨{parity},by decide⟩ ⟨{ordinal},by decide⟩ = ({total}:ℤ) := by\n"
        body += "  rw [←pairEndpoint_whole]\n"
        for start in starts[:-1]:
            remain = len(indices)-start-thickness
            body += (f"  rw [show {len(indices)-start}={thickness}+{remain} by decide,"
                     f"pairEndpoint_split,refund{a}_{start}]\n")
        body += f"  rw [refund{a}_{starts[-1]}] <;> decide\n\n"
    body += """theorem common_first_checked (p : Fin 2) :
    firstRefund p≤(trim (liftParity p (firstOrdinal p)):ℤ)*analyticPairWord p (firstOrdinal p) := by
  fin_cases p
  · rw [show firstOrdinal (⟨0,by decide⟩:Fin 2)=⟨0,by decide⟩ from rfl,refund2260]
    decide
  · rw [show firstOrdinal (⟨1,by decide⟩:Fin 2)=⟨0,by decide⟩ from rfl,refund2261]
    decide

theorem common_last_checked (p : Fin 2) :
    lastRefund p≤(trim (liftParity p (terminalOrdinal p)):ℤ)*analyticPairWord p (terminalOrdinal p) := by
  fin_cases p
  · rw [show terminalOrdinal (⟨0,by decide⟩:Fin 2)=⟨16,by decide⟩ from rfl,refund2292]
    decide
  · rw [show terminalOrdinal (⟨1,by decide⟩:Fin 2)=⟨15,by decide⟩ from rfl,refund2291]
    decide

theorem checked_commonRefundChord (k : Fin 33) :
    commonRefundChord k ≤ (trim k:ℝ)*partitionedAnalyticCredit k+(trim k:ℝ)*4410000 :=
  commonRefundChord_sound common_first_checked common_last_checked k

#print axioms checked_commonRefundChord

end
"""
    write("RefundEndpoints", [f"{MODULE}.RefundEndpoint{start}" for start in starts], body)


if __name__ == "__main__":
    main()
