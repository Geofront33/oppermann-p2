#!/usr/bin/env python3
"""Assemble the two marking chords with the same physical and analytic refunds."""

from pathlib import Path
import sys

PROJECT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(PROJECT))

from scripts.gen_d9_shared2260_core import ANALYTIC, MODULE, NAME, OLD, replace


def local(start, stop):
    span = stop-start
    offset = start-2260
    name = f"AdaptiveD9CompactBand{start}Through{stop}"
    module = f"OppermannP2.Analytic.{name}"
    stock = (ANALYTIC / OLD / "Endpoint.lean").read_text()
    marking = replace(stock[stock.index("private theorem mark_split"):stock.index("theorem endpoint_margin_floor")],
                      {9:span,232:233,254:255,255:256})
    return f"""import {module}.Transfer
import {module}.PhysicalGross
import {module}.PhysicalTail
import {module}.MarkerChord
import {MODULE}.RefundEndpoints
import {MODULE}.AffineRefund

/-! Local marking with the global two-parity D8 refund of scores 2260–2292. -/

namespace OppermannP2.{name}

open Finset HalfTable AdaptiveD9CompactPhysical
open SievePointwise (dyadicSquareDebit)
open AdaptiveD9BandAxes (phase)
open BrunBudget (PowerWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

def globalIndex (k : Fin {span}) : Fin 33 := ⟨{offset}+k.val, by have fit := k.isLt; omega⟩

private theorem height_global (k : Fin {span}) : Common.localHeight (globalIndex k)=localHeight k := by
  simp [Common.localHeight,globalIndex,localHeight] <;> omega

private theorem trim_global (k : Fin {span}) : Common.trim (globalIndex k)=trim k := by
  simp [Common.trim,globalIndex,trim] <;> omega

private theorem K_global (k : Fin {span}) : Common.K (globalIndex k)=K k := by
  simp only [K,Common.K,height_global]

private theorem tables_global (k : Fin {span}) : Common.tables (globalIndex k)=tables k := by
  funext v
  simp only [tables,Common.tables,height_global]

private theorem credit_global (k : Fin {span}) : Common.credit (globalIndex k)=credit k := by
  simp only [Common.credit,credit,K_global,tables_global,height_global,trim_global]

{marking}
private theorem shared_margin_floor (k : Fin {span}) :
    (1190000000:ℝ)*trim k ≤ physicalGrossLower k-physicalMarkUpper k+
      Common.physicalPairAffineLower (globalIndex k) -(trim k:ℝ)*1-localMarkChord k+
      Common.commonRefundChord (globalIndex k) := by
  fin_cases k <;> simp [physicalGrossLower,growingGrossLower,endpointGrossReceipts,physicalMarkUpper,
    physicalMarkEnvelope,Common.physicalPairAffineLower,Common.affineRefundReceipt,Common.firstPhysicalHeight,
    localMarkChord,Common.commonRefundChord,AdaptiveD9BandAxes.bandChord,AdaptiveD9BandAxes.chord,
    AdaptiveD9BandAxes.phase,AdaptiveD9BandAxes.ordinal,AdaptiveD9BandAxes.last,AdaptiveD9BandAxes.axisLength,
    firstPhysicalHeight,lastPhysicalHeight,AdaptiveD9BandAxes.lift,AdaptiveD9BandAxes.first,
    firstMarkPrice,lastMarkPrice,localHeight,trim,globalIndex,Common.localHeight,Common.trim,
    markLeft,markRight,firstMarked,lastMarked,liftParity,terminalOrdinal,Common.firstRefund,Common.lastRefund,
    Fin.ext_iff] <;> norm_num

theorem verified {{n : ℕ}} (lo : 2^{start} ≤ (n^2+2*n)^4) (hi : (n^2+2*n)^4 < 2^{stop}) : HoldsAt n := by
  refine of_margin_with packedPower packedPower_certified (fun k => ?_) lo hi
  have gross := physical_gross k
  have physical_mark := physical_mark_tail k
  have physical_pair := Common.physicalPairAffineLower_sound (globalIndex k)
  have yp : (0:ℝ)<trim k := by exact_mod_cast (show 0<trim k by unfold trim; omega)
  have marks := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (mark_split packedPower k) : (_:ℝ) ≤ _) yp.le
  have refunded := Common.partitioned_credit_le (globalIndex k)
  rw [credit_global] at refunded
  have refunds := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr refunded : (_:ℝ) ≤ _) yp.le
  have analytic_marks := localMarkChord_sound k
  have analytic_refund := Common.checked_commonRefundChord (globalIndex k)
  have floor := shared_margin_floor k
  have clear : (0:ℝ) < (trim k:ℝ)*(marginFor packedPower k:ℝ) := by
    unfold marginFor
    rw [square_eq k]
    simp only [trim_global] at physical_pair analytic_refund refunds
    simp only [Int.cast_sub,Int.cast_add,Int.cast_natCast,Int.cast_one,Nat.cast_add,mul_add,mul_sub] at marks refunds ⊢
    rw [Nat.cast_sum] at refunds
    linarith only [gross,physical_mark,physical_pair,marks,refunds,analytic_marks,analytic_refund,floor,yp]
  have realPos : (0:ℝ)<(marginFor packedPower k:ℝ) := (mul_pos_iff_of_pos_left yp).mp clear
  exact_mod_cast realPos

#print axioms shared_margin_floor
#print axioms verified

end
end OppermannP2.{name}
""".replace("Common.", f"{NAME}.")


def main():
    for start, stop in [(2260,2276),(2276,2293)]:
        goal = ANALYTIC / f"AdaptiveD9CompactBand{start}Through{stop}" / "SharedFinish.lean"
        goal.write_text(local(start, stop))
    (ANALYTIC / f"{NAME}.lean").write_text("""import OppermannP2.Analytic.AdaptiveD9CompactBand2260Through2276.SharedFinish
import OppermannP2.Analytic.AdaptiveD9CompactBand2276Through2293.SharedFinish

namespace OppermannP2

theorem compact_2260_through2293 {n : ℕ}
    (lo : 2^2260 ≤ (n^2+2*n)^4) (hi : (n^2+2*n)^4 < 2^2293) : HoldsAt n := by
  by_cases split : (n^2+2*n)^4 < 2^2276
  · exact AdaptiveD9CompactBand2260Through2276.verified lo split
  · exact AdaptiveD9CompactBand2276Through2293.verified (Nat.le_of_not_gt split) hi

#print axioms compact_2260_through2293

end OppermannP2
""")


if __name__ == "__main__":
    main()
