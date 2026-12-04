import OppermannP2.Analytic.AdaptiveD9CompactBand2096Through2110.PhysicalPair
import Mathlib.Data.Rat.BigOperators

/-! The physical lower bill is checked on the rational grid. -/

namespace OppermannP2.AdaptiveD9CompactBand2096Through2110

open Finset
open AdaptiveD9BandAxes (phase)
open AdaptiveD9BandFixedPhysical (initialGap growth)

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000
set_option exponentiation.threshold 10000000

private def growthQ (J₀ Y₀ J Y : ℕ) (b : ℕ×ℕ) : ℚ :=
  1+((4*((J-Y)-(J₀-Y₀)):ℕ):ℚ)/(initialGap J₀ Y₀ b:ℚ)

private theorem growthQ_real (J₀ Y₀ J Y : ℕ) (b : ℕ×ℕ) :
    (growthQ J₀ Y₀ J Y b:ℝ)=growth J₀ Y₀ J Y b := by
  simp [growthQ,growth]

private def pairLowerQ (k : Fin 14) : ℚ :=
  let p := phase k
  let first := firstPhysicalHeight p
  let last := lastPhysicalHeight p
  let boxes := physicalBoxes p
  bif k.val==first.val then
    (trim k:ℚ)*∑ b∈boxes, (firstBoxPrice p b:ℚ)
  else bif k.val==last.val then
    (trim k:ℚ)*∑ b∈boxes, (lastBoxPrice p b:ℚ)
  else
    (∑ b∈boxes, growthQ (localHeight first+1) (trim first) (localHeight k+1) (trim k) b*
      ((trim first:ℚ)*firstBoxPrice p b))-((boxes.card:ℚ)*256)*trim k

private theorem pairLowerQ_real (k : Fin 14) : (pairLowerQ k:ℝ)=physicalPairLower k := by
  by_cases first : k=firstPhysicalHeight (phase k)
  · have bit : (k.val==(firstPhysicalHeight (phase k)).val)=true :=
      beq_iff_eq.mpr (congrArg Fin.val first)
    simp [pairLowerQ,physicalPairLower,bit,ite_eq_left first,Rat.cast_sum]
  have notFirst : (k.val==(firstPhysicalHeight (phase k)).val)=false :=
    Bool.eq_false_iff.mpr (fun h => first (Fin.ext (beq_iff_eq.mp h)))
  by_cases last : k=lastPhysicalHeight (phase k)
  · have bit : (k.val==(lastPhysicalHeight (phase k)).val)=true :=
      beq_iff_eq.mpr (congrArg Fin.val last)
    simp [pairLowerQ,physicalPairLower,notFirst,bit,ite_eq_right first,ite_eq_left last,Rat.cast_sum]
  have notLast : (k.val==(lastPhysicalHeight (phase k)).val)=false :=
    Bool.eq_false_iff.mpr (fun h => last (Fin.ext (beq_iff_eq.mp h)))
  simp [pairLowerQ,physicalPairLower,notFirst,notLast,ite_eq_right first,ite_eq_right last,
    growingPhysicalRefund,Rat.cast_sum,growthQ_real]

def physicalPairFloor (k : Fin 14) : ℕ :=
  #[22983057335025,23042438536000,23018777300121,23078195844271,23054503038017,23113958925343,23090228775913,23149722006415,23125954513809,23185485087487,23161680251705,23221248168558,23476668530120,23535676260372][k.val]!

private theorem physicalPairQ_floor : ∀ k : Fin 14, (physicalPairFloor k:ℚ)≤pairLowerQ k := by
  intro k
  fin_cases k <;> decide +kernel

theorem physicalPair_floor_le (k : Fin 14) : (physicalPairFloor k:ℝ)≤physicalPairLower k := by
  have bound : ((physicalPairFloor k:ℚ):ℝ)≤(pairLowerQ k:ℝ) := by exact_mod_cast physicalPairQ_floor k
  simpa only [Rat.cast_natCast,pairLowerQ_real] using bound

#print axioms physicalPair_floor_le

end OppermannP2.AdaptiveD9CompactBand2096Through2110
