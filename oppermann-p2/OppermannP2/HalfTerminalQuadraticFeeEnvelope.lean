import OppermannP2.HalfTerminalQuadraticHeadCostReplay
import OppermannP2.HalfTerminalQuadraticSharedTail

namespace OppermannP2.HalfTerminalQuadratic.CompressedTail

open Finset LegendreP2
open Elementary (up)
open Joint.PrimeSegments (scoreAt)
open private cut₁ cut₂ from OppermannP2.HalfTerminalQuadraticBankFees

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 50000

def rationalPanel (base count shift : ℕ) (words : SharedMoments) : ℚ :=
  let last := base+count-1
  let scale := (SharedMoments.scale:ℚ)
  let delta := (shift:ℚ)
  words.first/scale-delta*(words.second/scale) +
    (delta^2/((base+delta)*(last+delta)))*
      ((base*last+delta*(base+last))*(words.third/scale)-delta*base*last*(words.fourth/scale))

private theorem rationalPanel_cast (base count shift : ℕ) (words : SharedMoments) :
    (rationalPanel base count shift words:ℝ) =
      reciprocalMomentEnvelope base (↑(base+count-1):ℝ) shift
        (words.first/(SharedMoments.scale:ℝ)) (words.second/(SharedMoments.scale:ℝ))
        (words.third/(SharedMoments.scale:ℝ)) (words.fourth/(SharedMoments.scale:ℝ)) := by
  simp [rationalPanel,reciprocalMomentEnvelope]

def twoPanelTailCap (initial base leftCount rightCount shift Y ticks : ℕ) (left right : SharedMoments) : ℚ :=
  let both := left.add right
  let count := leftCount+rightCount
  let C := (ticks:ℚ)/centeredPrecision
  let principal := rationalPanel base leftCount shift left+rationalPanel (base+leftCount) rightCount shift right
  (principal-(4999/10000:ℚ)*((base:ℚ)/(base+(shift:ℚ)))^2*(both.second/(SharedMoments.scale:ℚ)) +
    ((initial+both.variation:ℕ):ℚ)*C+both.variation/12001)/Y +
    (count:ℚ)/base+(count:ℚ)*C+(count:ℚ)/12001+3*count

theorem centered_tail_le_of_panels {base leftCount rightCount shift Y ticks limit : ℕ}
    (raw : ℕ → ℕ) (positive : 0<base) (trim : 0<Y) (first : 3334≤base+shift)
    (last : raw (leftCount+rightCount)=0)
    (tick : ∀ j∈range (leftCount+rightCount), centeredUpperTicks (base+shift+j+1)≤ticks)
    {left right : SharedMoments}
    (leftChecked : SharedMoments.sumFromAt base raw 0 leftCount=left)
    (rightChecked : SharedMoments.sumFromAt (base+leftCount) (fun j => raw (leftCount+j)) 0 rightCount=right)
    (room : twoPanelTailCap (raw 0) base leftCount rightCount shift Y ticks left right≤limit) :
    (∑ j∈range (leftCount+rightCount),
      centeredFee (base+shift+j) (up (raw j) Y) (up (raw (j+1)) Y)) ≤ limit := by
  have total : SharedMoments.sumFromAt base raw 0 (leftCount+rightCount)=left.add right := by
    rw [SharedMoments.sumFromAt_split,Nat.zero_add]
    exact congrArg₂ SharedMoments.add leftChecked
      ((SharedMoments.sumFromAt_shift base raw leftCount rightCount).trans rightChecked)
  have lm := SharedMoments.soundAt positive leftChecked
  have rm := SharedMoments.soundAt (by omega : 0<base+leftCount) rightChecked
  have tm := SharedMoments.soundAt positive total
  have lb := reciprocal_sum_le_moments (d:=shift) raw positive lm.1 lm.2.1 lm.2.2.1 lm.2.2.2.1
  have rb := reciprocal_sum_le_moments (d:=shift) (fun j => raw (leftCount+j)) (by omega)
    rm.1 rm.2.1 rm.2.2.1 rm.2.2.2.1
  rw [←rationalPanel_cast] at lb rb
  have sumBound := reciprocal_sum_le_two_panels raw lb rb
  have answer := centered_tail_le_of_corrected_principal raw positive first trim last tick sumBound tm.2.1
  rw [tm.2.2.2.2] at answer
  have realCap :
      ((∑ j∈range (leftCount+rightCount),
        centeredFee (base+shift+j) (up (raw j) Y) (up (raw (j+1)) Y):ℕ):ℝ) ≤
      (twoPanelTailCap (raw 0) base leftCount rightCount shift Y ticks left right:ℝ) := by
    convert answer using 1
    norm_num [twoPanelTailCap,Nat.add_zero,mul_assoc]
  exact_mod_cast realCap.trans (show (twoPanelTailCap (raw 0) base leftCount rightCount shift Y ticks left right:ℝ)
    ≤ (limit:ℝ) by exact_mod_cast room)

/-- The centered head cost uses only the 6,593 scores before 8193. -/
theorem headPrefix_congr {f g : ℕ → ℕ} (same : ∀ k<8193, f k=g k) : headPrefix f=headPrefix g := by
  have low : lowWord f=lowWord g := by
    unfold lowWord
    apply sum_congr rfl
    intro j member
    have inside := mem_range.mp member
    rw [same _ (by unfold cut₁ cut₂ at *; omega)]
  have middle : middleWord f=middleWord g := by
    unfold middleWord
    apply sum_congr rfl
    intro j member
    have before (d : ℕ) (small : d<4) : scoreAt j+d<8193 := by
      have inside := mem_range.mp member
      unfold scoreAt
      omega
    simp only [fourFees,same _ (by simpa using before 0 (by decide)),same _ (before 1 (by decide)),
      same _ (before 2 (by decide)),same _ (before 3 (by decide))]
  have late :
      (∑ j∈range 4992,centeredFee (3200+j) (f (3200+j)) (f (3200+j+1))) =
        ∑ j∈range 4992,centeredFee (3200+j) (g (3200+j)) (g (3200+j+1)) := by
    apply sum_congr rfl
    intro j member
    have inside := mem_range.mp member
    rw [same _ (by omega),same _ (by omega)]
  unfold headPrefix
  rw [low,middle,late]

/-- Keep the difference across the two parts as one exact centered fee. -/
theorem centeredMarkingWord_head_tail {Y : ℕ} (fits : 8193≤Y) (fees : ℕ → ℕ) (closed : fees Y=0) :
    centeredMarkingWord Y fees = headPrefix fees+centeredFee 8192 (fees 8192) (fees 8193)+
      ∑ j∈range (Y-8193),centeredFee (8193+j) (fees (8193+j)) (fees (8193+j+1)) := by
  rw [centeredMarkingWord_split _ (cut:=8193) (by decide) fits closed]
  unfold headPrefix
  rw [show 8193-3200=4992+1 by rfl,sum_range_succ]
  simp only [←Nat.add_assoc]

#print axioms centered_tail_le_of_panels
#print axioms headPrefix_congr
#print axioms centeredMarkingWord_head_tail

end OppermannP2.HalfTerminalQuadratic.CompressedTail
