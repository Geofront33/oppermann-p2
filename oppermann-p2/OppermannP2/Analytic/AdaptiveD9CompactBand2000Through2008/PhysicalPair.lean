import OppermannP2.Analytic.AdaptiveD9CompactBand2000Through2008.PhysicalPairArithmetic
import OppermannP2.Analytic.AdaptiveD9CompactBand2000Through2008.PhysicalMonotone

/-! Reuse just the initial diagonal box prices of each parity. -/

namespace OppermannP2.AdaptiveD9CompactBand2000Through2008

open Finset HalfTable FineD9 AdaptiveD9CompactPhysical
open AdaptiveD9BandPhysical (fixed_pair_tiles)
open HalfTable.Packed.AdaptiveD9CompactD3

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0

noncomputable section

private def phase (k : Fin 8) : Fin 2 := ⟨k.val%2,Nat.mod_lt _ (by decide)⟩
private def phaseHeight (k : Fin 8) : Fin 8 := ⟨(phase k).val,by have fit := (phase k).isLt; omega⟩
private theorem phase_height_num (k : Fin 8) : (phaseHeight k).val=k.val%2 := rfl

private theorem phase_shape (k : Fin 8) :
    trim (phaseHeight k)=979 ∧ localHeight (phaseHeight k)=2000+(phase k).val ∧ K (phaseHeight k)=4033 := by
  have fit := (phase k).isLt
  fin_cases k <;> decide

private theorem readout_even : ∀ k : Fin 8, localHeight k%2=0 →
    Shared2008.Readout.shift (localHeight k) ≤ Shared2008.Readout.shift (localHeight (phaseHeight k)) ∧
    Shared2008.Readout.shift (localHeight (phaseHeight k)) ≤ 16 := by decide +kernel

private theorem readout_odd : ∀ k : Fin 8, localHeight k%2≠0 →
    Shared2007.Readout.shift (localHeight k) ≤ Shared2007.Readout.shift (localHeight (phaseHeight k)) ∧
    Shared2007.Readout.shift (localHeight (phaseHeight k)) ≤ 12 := by decide +kernel

private theorem table_order (k : Fin 8) {v s : ℕ} (stage : v∈Icc 193 252) (room : s<4033) :
    tables k v false s ≤ tables (phaseHeight k) v false s := by
  have fit := k.isLt
  have phaseFit := (phase k).isLt
  have parity : localHeight k%2=localHeight (phaseHeight k)%2 := by
    simp only [localHeight,phase_height_num]
    omega
  by_cases even : localHeight k%2=0
  · have even₀ := parity.symm.trans even
    have ⟨order,fit⟩ := readout_even k even
    have before := Nat.add_le_add_right order s
    have live := Nat.add_lt_add_of_le_of_lt fit room
    simpa only [tables,ite_eq_left even,ite_eq_left even₀] using panel2008_monotone stage false _ _ before live
  · have odd₀ : localHeight (phaseHeight k)%2≠0 := by omega
    have ⟨order,fit⟩ := readout_odd k even
    have before := Nat.add_le_add_right order s
    have live := Nat.add_lt_add_of_le_of_lt fit room
    simpa only [tables,ite_eq_right even,ite_eq_right odd₀] using panel2007_monotone stage false _ _ before live

private theorem unchanged (p : Fin 15) (k : Fin 8) :
    localFineTiles 4033 0 194 (localHeight (phaseHeight k)+1) 979 252 (initialPair p)=
      localFineTiles 4033 0 194 (localHeight k+1) (trim k) 252 (initialPair p) := by
  have fit := p.isLt
  have kfit := k.isLt
  unfold initialPair
  rw [fixed_pair_tiles (by omega) (by omega) (by unfold localHeight; omega)]
  rw [fixed_pair_tiles (by unfold trim; omega) (by omega) (by unfold localHeight trim; omega)]

private theorem tile_count (p : Fin 15) (k : Fin 8) :
    (localFineTiles 4033 0 194 (localHeight (phaseHeight k)+1) 979 252 (initialPair p)).card ≤ 256 := by
  unfold localFineTiles initialPair
  refine (card_filter_le ..).trans ?_
  rw [card_product,Nat.card_Ico,Nat.card_Ico]
  exact Nat.mul_le_mul (by omega : _ ≤ 16) (by omega : _ ≤ 16)

private theorem paid_initial (k : Fin 8) (p : Fin 15) :
    paidInitialPair (phase k) p ≤
      boxWord (tables (phaseHeight k)) 4033 194 (localHeight (phaseHeight k)+1) 979 (initialPair p) := by
  have proof : InitialPairCondition (phase k) p := by
    generalize hp : phase k = j
    fin_cases j
    · exact initialPair_first p
    · exact initialPair_second p
  unfold InitialPairCondition at proof
  change paidInitialPair (phase k) p ≤ boxWord (tables (phaseHeight k)) (K (phaseHeight k)) 194
    (localHeight (phaseHeight k)+1) (trim (phaseHeight k)) (initialPair p) at proof
  simpa only [(phase_shape k).1,(phase_shape k).2.2] using proof

private def refundGrowth (k : Fin 8) : ℝ := 1+(4*(trim k-979):ℕ)/(2550+4*(phase k).val:ℕ)

private theorem diagonal_price (k : Fin 8) (p : Fin 15) :
    refundGrowth k*(979*(paidInitialPair (phase k) p:ℝ)) ≤
      (trim k:ℝ)*boxWord (tables k) (K k) 194 (localHeight k+1) (trim k) (initialPair p)+256*trim k := by
  have fit := k.isLt
  have phaseFit := (phase k).isLt
  have step : (localHeight k+1-trim k) - (localHeight (phaseHeight k)+1-979)=trim k-979 := by
    simp only [localHeight,trim,phase_height_num]
    omega
  have later : localHeight (phaseHeight k)+1-979 ≤ localHeight k+1-trim k := by
    simp only [localHeight,trim,phase_height_num]
    omega
  have grow := boxWord_grows_from_initial (tables (phaseHeight k)) (b:=initialPair p)
    (K:=4033) (Z:=194) (cap:=2550+4*(phase k).val) (by omega) (by unfold trim; omega)
    later (unchanged p k) (fun i live => by
      change i∈localFineTiles 4033 0 194 (localHeight (phaseHeight k)+1) 979 252 (initialPair p) at live
      simp only [localFineTiles,mem_filter,mem_product,mem_Ico] at live
      have ll := live.1.1.1
      have rr := live.1.2.1
      simp only [max_le_iff] at ll rr
      unfold initialPair at ll rr
      simp only [(phase_shape k).2.1]
      omega)
  rw [step] at grow
  have compare : boxWord (tables (phaseHeight k)) 4033 194 (localHeight k+1) (trim k) (initialPair p) ≤
      boxWord (tables k) (K k) 194 (localHeight k+1) (trim k) (initialPair p) := by
    apply boxWord_mono
    · unfold K
      split
      · unfold Shared2008.Readout.shift AnchoredSeed.offset localHeight
        omega
      · rename_i odd
        unfold Shared2007.Readout.shift AnchoredSeed.offset localHeight at *
        omega
    · intro i live
      change i∈localFineTiles 4033 0 194 (localHeight k+1) (trim k) 252 (initialPair p) at live
      simp only [localFineTiles,mem_filter,mem_product,mem_Ico] at live
      have low := live.1.1.1
      have high := live.1.1.2
      have addr := live.2.2.1
      simp only [max_le_iff] at low
      simp only [lt_min_iff] at high
      apply table_order k _ addr
      unfold pairCutoff rangePairCutoff
      exact mem_Icc.mpr ⟨by omega,by omega⟩
  have paid : (paidInitialPair (phase k) p:ℝ) ≤
      (boxWord (tables (phaseHeight k)) 4033 194 (localHeight (phaseHeight k)+1) 979 (initialPair p):ℝ) := by
    exact_mod_cast paid_initial k p
  have area : (boxWord (tables (phaseHeight k)) 4033 194 (localHeight k+1) (trim k) (initialPair p):ℝ) ≤
      (boxWord (tables k) (K k) 194 (localHeight k+1) (trim k) (initialPair p):ℝ) := by exact_mod_cast compare
  have count : ((localFineTiles 4033 0 194 (localHeight (phaseHeight k)+1) 979 252 (initialPair p)).card:ℝ) ≤ 256 := by
    exact_mod_cast tile_count p k
  unfold refundGrowth
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left paid (by norm_num)) (by positivity)
    _ ≤ _ := grow
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left area (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_right count (Nat.cast_nonneg _))

def physicalPairLower (k : Fin 8) : ℝ :=
  refundGrowth k*(979*(∑ p : Fin 15, (paidInitialPair (phase k) p:ℝ)))-3840*trim k

private theorem paid_sums : ∀ s : Fin 2, (∑ p : Fin 15, paidInitialPair s p) =
    if s.val=0 then 6855167651 else 6881441645 := by decide +kernel

theorem physicalPairLower_formula (k : Fin 8) :
    physicalPairLower k = (1+(4*(trim k-979):ℕ)/(2550+4*(localHeight k%2):ℕ))*
      (979*(if localHeight k%2=0 then 6855167651 else 6881441645):ℝ)-3840*trim k := by
  have parity : (phase k).val=localHeight k%2 := by
    change k.val%2=(2000+k.val)%2
    omega
  unfold physicalPairLower refundGrowth
  rw [←Nat.cast_sum,paid_sums,parity]
  split <;> rfl

theorem physical_pair_sum (k : Fin 8) : physicalPairLower k ≤
    (trim k:ℝ)*∑ p : Fin 15, (boxWord (tables k) (K k) 194 (localHeight k+1) (trim k) (initialPair p):ℝ) := by
  have total := sum_le_sum (s:=Finset.univ) (fun p (_ : p∈Finset.univ) => diagonal_price k p)
  rw [sum_add_distrib,←mul_sum,←mul_sum,←mul_sum] at total
  have adjust : (∑ _ : Fin 15, (256:ℝ)*trim k)=3840*trim k := by simp; ring
  rw [adjust] at total
  unfold physicalPairLower
  linarith only [total]

#print axioms physical_pair_sum
#print axioms physicalPairLower_formula

end
end OppermannP2.AdaptiveD9CompactBand2000Through2008
