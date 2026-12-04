import OppermannP2.DyadicBandNoPairs
import LegendreP2.ProofNumeral

/-! Read the two high-pilot D3 outputs without replaying the packed
recurrence. The lower readout uses one digit. The upper readout strips
the unused low addresses before computing the 82 marked-quarter words. -/

namespace OppermannP2.HalfTable.Packed.HighReadout

open Finset DyadicBandNoPairs
open LegendreP2.FiniteSieve.SimdWords (digit drop digit_drop)

/-- Keep the first quarter's predecessor address so the remaining
indices are exactly 4, 8, ..., 328. -/
def topStart : ℕ := offset + 4*split

def topTerm (tail q : ℕ) : ℕ :=
  roundProduct
    (FinePrimeMass.weightedUpper scale (4*q) (4*(q+1)) (4*Y))
    (scale+digit tail (4*(q+1-split)))

def topOfTail (tail : ℕ) : ℕ :=
  ((List.range' split (Y-split)).map (topTerm tail)).sum

private theorem top_term_eq (w : Rows) (s : ℕ) {q : ℕ} (hq : split ≤ q) :
    topTerm (drop (lane w true) (s+4*split)) q =
      FineD9.markedRangeWord (read w) s (4*q) (4*(q+1)) Y := by
  unfold topTerm FineD9.markedRangeWord read
  rw [digit_drop]
  have address : (s+4*split) + 4*(q+1-split) = s + 4*(q+1) := by
    rw [Nat.add_assoc,← Nat.mul_add,Nat.add_comm split,
      Nat.sub_add_cancel (hq.trans (Nat.le_succ q))]
  rw [address]

/-- A small certified tail suffices to recover the entire top word. -/
theorem top_eq_at_of_tail {w : Rows} {s tail : ℕ}
    (readout : drop (lane w true) (s+4*split) = tail) :
    topLaneAt s (read w) = topOfTail tail := by
  unfold topOfTail topLaneAt
  have endpoint : split + (Y-split) = Y := by decide
  rw [← List.sum_toFinset _ List.nodup_range', List.toFinset_range'_1, endpoint, ← readout]
  apply sum_congr rfl
  intro q hq
  exact (top_term_eq w s (mem_Ico.mp hq).1).symm

theorem top_eq_of_tail {w : Rows} {tail : ℕ}
    (readout : drop (lane w true) topStart = tail) :
    topLane (read w) = topOfTail tail :=
  top_eq_at_of_tail readout

open Lean Meta Elab Term in
private def readPackedLane (row : Syntax) (upper : Bool) : TermElabM ℕ := do
  let e ← elabTermAndSynthesize row (mkConst ``Rows)
  let pair ← withTransparency .all (whnf e)
  unless pair.isAppOfArity ``Prod.mk 4 do
    throwError "expected a packed pair"
  let expr := pair.getAppArgs[if upper then 3 else 2]!
  let some word ← LegendreP2.ProofNumeral.decode? expr
    | throwError "expected an encoded packed lane"
  return word

open Lean Elab Term in
/-- Untrusted proposal for the lower digit. The caller checks it by
definitional equality against the actual packed row. -/
elab "packedLowerDigit% " row:term ", " index:num : term => do
  let word ← readPackedLane row false
  return mkRawNatLit (digit word index.getNat)

open Lean Elab Term in
/-- Untrusted proposal for the upper tail. The caller checks it by
definitional equality against the actual packed row. -/
elab "packedUpperTail% " row:term ", " start:num : term => do
  let word ← readPackedLane row true
  return mkRawNatLit (drop word start.getNat)

open Lean Elab Term in
/-- Untrusted proposal for the lower tail, checked by definitional equality. -/
elab "packedLowerTail% " row:term ", " start:num : term => do
  let word ← readPackedLane row false
  return mkRawNatLit (drop word start.getNat)

end OppermannP2.HalfTable.Packed.HighReadout
