import OppermannP2.HalfTerminalQuadraticHeadChord
import OppermannP2.HalfTerminalBankReplay

/-! Read each head ledger as a sum of independent, reusable checked blocks. -/

namespace OppermannP2.HalfTerminalQuadratic.CompressedTail

open Finset LegendreP2
open Elementary (up)
open Joint.PrimeSegments (scoreAt recorded)

set_option Elab.async false

def costWindow (cost : ℕ → ℕ) (start count : ℕ) : ℕ :=
  ((List.range' start count).map cost).sum

theorem joinCost {cost : ℕ → ℕ} {start count next rest first last : ℕ}
    (seam : start+count=next)
    (left : costWindow cost start count=first) (right : costWindow cost next rest=last) :
    costWindow cost start (count+rest)=first+last := by
  unfold costWindow at *
  rw [←List.range'_append_1,List.map_append,List.sum_append,seam,left,right]

private theorem costWindow_zero (cost : ℕ → ℕ) (count : ℕ) :
    costWindow cost 0 count=∑ j∈range count,cost j := by
  unfold costWindow
  rw [←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]
  simp

def middleCharge (f : ℕ → ℕ) (j : ℕ) : ℕ :=
  up (fourFees f (scoreAt j)*(recorded j).upper) (2^70)

def centeredCharge (f : ℕ → ℕ) (j : ℕ) : ℕ :=
  centeredFee (3200+j) (f (3200+j)) (f (3200+j+1))

theorem headPrefix_of_replay {f : ℕ → ℕ} {low middle late : ℕ}
    (early : lowWordFromBank f=low)
    (mid : costWindow (middleCharge f) 0 96=middle)
    (high : costWindow (centeredCharge f) 0 4992=late) : headPrefix f=low+middle+late := by
  rw [costWindow_zero] at mid high
  unfold headPrefix middleWord
  rw [lowWord_eq_bank,early,←mid,←high]
  rfl

#print axioms headPrefix_of_replay

end OppermannP2.HalfTerminalQuadratic.CompressedTail
