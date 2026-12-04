import OppermannP2.HalfTerminalQuadraticCompressedRows

/-! Reuse the two panels, the suffix summaries, and one set of rounding
bounds for the relative tail of every compressed bridge row. -/

namespace OppermannP2.HalfTerminalQuadratic.CompressedTail

open Finset LegendreP2.Elementary
open private rawLast rightWords rightReindexed from OppermannP2.HalfTerminalQuadraticCompressedShared

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

private def panelCap (A B d : ℕ) (words : SharedMoments) : ℚ :=
  let x : ℚ := A
  let y : ℚ := B
  let shift : ℚ := d
  let scale : ℚ := SharedMoments.scale
  words.first/scale-shift*(words.second/scale) +
    shift^2/((x+shift)*(y+shift))*
      ((x*y+shift*(x+y))*(words.third/scale)-shift*x*y*(words.fourth/scale))

private theorem panelCap_cast (A B d : ℕ) (words : SharedMoments) :
    (panelCap A B d words:ℝ)=reciprocalMomentEnvelope A B d
      ((words.first:ℝ)/SharedMoments.scale) ((words.second:ℝ)/SharedMoments.scale)
      ((words.third:ℝ)/SharedMoments.scale) ((words.fourth:ℝ)/SharedMoments.scale) := by
  simp [panelCap,reciprocalMomentEnvelope]

private def rowCap (index : ℕ) (words : SharedMoments) : ℚ :=
  let start := index*4
  let d := 1660-start
  let variation := words.variation+rightWords.variation
  (panelCap (6533+start) 9999 d words + panelCap 10000 29035 d rightWords +
    (raw start+variation:ℕ)*(21100500/(centeredPrecision:ℚ))+(variation:ℚ)/12001)/(30696-start:ℕ) +
    ((3*(22503-start)+6:ℕ):ℚ)

private theorem numeric_checked :
    (rowLedgers.zipIdx.all fun pair => decide (rowCap pair.2 pair.1.1 ≤ (pair.1.2:ℚ)))=true := by
  decide +kernel

private theorem numeric_bound (i : Fin 416) : (rowCap i.val (rowLedger i).1:ℝ) ≤ (rowLedger i).2 := by
  have fits : i.val < rowLedgers.length := by simpa only [rowLedgers_length] using i.isLt
  have member : (rowLedger i,i.val)∈rowLedgers.zipIdx := by
    apply List.mem_iff_getElem.mpr
    exact ⟨i.val,by simpa using fits,by simp [rowLedger]⟩
  have bound := of_decide_eq_true (List.all_eq_true.mp numeric_checked _ member)
  exact_mod_cast bound

theorem row_tail_debit (i : Fin 416) :
    (∑ j ∈ range (22503-i.val*4),centeredFee (8193+j)
      (up (raw (i.val*4+j)) (30696-i.val*4))
      (up (raw (i.val*4+(j+1))) (30696-i.val*4))) ≤ (rowLedger i).2 := by
  let start := i.val*4
  let base := 6533+start
  let leftCount := 3467-start
  let count := 22503-start
  let d := 1660-start
  let y := 30696-start
  let sliced (j : ℕ) := raw (start+j)
  let localWords := (rowLedger i).1
  have startFits : start ≤ 1660 := by unfold start; omega
  have leftEnd : start+leftCount=3467 := by unfold leftCount; omega
  have splitCount : count=leftCount+19036 := by unfold count leftCount; omega
  have middle : base+leftCount=10000 := by unfold base; omega
  have shift : base+d=8193 := by unfold base d; omega
  have live : 0<y := by unfold y; omega
  have leftChecked : SharedMoments.sumFromAt base sliced 0 leftCount=localWords := by
    exact (SharedMoments.sumFromAt_shift 6533 raw start leftCount).symm.trans (left_row_moment i)
  have leftBounds := SharedMoments.soundAt (by unfold base; omega) leftChecked
  have rightBounds := SharedMoments.soundAt (by decide) rightReindexed
  have endLeft : base+leftCount-1=9999 := by omega
  have lastPanel : (fun j => sliced (leftCount+j))=(fun j => raw (3467+j)) := by
    funext j
    unfold sliced
    rw [←Nat.add_assoc,leftEnd]
  have principalLeft : (∑ j∈range leftCount,(sliced j:ℝ)/((base+d+j:ℕ):ℝ)) ≤
      (panelCap base 9999 d localWords:ℝ) := by
    rw [panelCap_cast,←endLeft]
    exact reciprocal_sum_le_moments (d:=d) sliced (by unfold base; omega)
      leftBounds.1 leftBounds.2.1 leftBounds.2.2.1 leftBounds.2.2.2.1
  have principalRight : (∑ j∈range 19036,(sliced (leftCount+j):ℝ)/((base+leftCount+d+j:ℕ):ℝ)) ≤
      (panelCap 10000 29035 d rightWords:ℝ) := by
    rw [middle,panelCap_cast]
    have certified := reciprocal_sum_le_moments (d:=d) (base:=10000) (count:=19036) (fun j => raw (3467+j))
      (by decide) rightBounds.1 rightBounds.2.1 rightBounds.2.2.1 rightBounds.2.2.2.1
    have same (j : ℕ) : sliced (leftCount+j)=raw (3467+j) := congrFun lastPanel j
    simpa only [same,show (10000+19036-1:ℕ)=29035 by decide] using certified
  have principal : (∑ j∈range count,(sliced j:ℝ)/((base+d+j:ℕ):ℝ)) ≤
      (panelCap base 9999 d localWords:ℝ)+(panelCap 10000 29035 d rightWords:ℝ) := by
    rw [splitCount]
    exact reciprocal_sum_le_two_panels sliced principalLeft principalRight
  have last : sliced count=0 := by unfold sliced; rw [show start+count=22503 by unfold count; omega]; exact rawLast
  have variation : rawVariation sliced count=localWords.variation+rightWords.variation := by
    rw [splitCount,rawVariation_split,lastPanel,leftBounds.2.2.2.2,rightBounds.2.2.2.2]
  have centered := centered_tail_le_of_principal (base:=base) (d:=d) (Y:=y) (ticks:=21100500)
    sliced (by unfold base; omega) live last (fun j member => by
      have fit := mem_range.mp member
      have countFits : count ≤ 22503 := Nat.sub_le _ _
      exact compressed_tail_ticks (by omega) (by omega)) principal
  have countUpper : (count:ℝ) ≤ 22503 := by exact_mod_cast (Nat.sub_le 22503 start)
  have baseLower : (6533:ℝ) ≤ base := by
    exact_mod_cast (show 6533 ≤ base by unfold base; omega)
  have ratio : (count:ℝ)/base ≤ (22503:ℝ)/6533 := by gcongr
  have rounding : (count:ℝ)/base+(count:ℝ)*(21100500/(centeredPrecision:ℝ))+(count:ℝ)/12001 ≤ 6 := by
    calc
      _ ≤ (22503:ℝ)/6533+22503*(21100500/(centeredPrecision:ℝ))+22503/12001 := by
        gcongr
      _ ≤ _ := by norm_num [centeredPrecision]
  apply (Nat.cast_le (α:=ℝ)).mp
  rw [←shift]
  refine centered.trans ?_
  apply le_trans _ (numeric_bound i)
  rw [variation]
  change _ ≤ (rowCap i.val localWords:ℝ)
  have realCap : (rowCap i.val localWords:ℝ) =
      ((panelCap base 9999 d localWords:ℝ)+(panelCap 10000 29035 d rightWords:ℝ)+
       ((raw start+localWords.variation+rightWords.variation:ℕ):ℝ)*(21100500/(centeredPrecision:ℝ))+
       ((localWords.variation+rightWords.variation:ℕ):ℝ)/12001)/y+3*(count:ℝ)+6 := by
    simp only [rowCap,start,base,d,y,count,Rat.cast_div,Rat.cast_add,Rat.cast_mul,
      Rat.cast_natCast,Rat.cast_ofNat,Nat.cast_add,Nat.cast_mul]
    ring
  rw [realCap]
  simp only [sliced,Nat.add_zero,Nat.cast_add,Nat.cast_ofNat,←add_assoc]
  linarith only [rounding]

#print axioms row_tail_debit

end OppermannP2.HalfTerminalQuadratic.CompressedTail
