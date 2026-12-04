import OppermannP2.Analytic.AdaptiveD9CompactBand2037Through2055.PhysicalPairArithmetic
import OppermannP2.Analytic.AdaptiveD9CompactBand2037Through2055.PhysicalMonotone

/-! Reuse just the initial diagonal box prices of each parity. -/

namespace OppermannP2.AdaptiveD9CompactBand2037Through2055

open Finset HalfTable FineD9 AdaptiveD9CompactPhysical
open AdaptiveD9BandPhysical (fixed_pair_tiles)
open HalfTable.Packed.AdaptiveD9CompactD3

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0

noncomputable section

private def phase (k : Fin 18) : Fin 2 := ⟨k.val%2,Nat.mod_lt _ (by decide)⟩
private def phaseHeight (k : Fin 18) : Fin 18 := ⟨(phase k).val,by have fit := (phase k).isLt; omega⟩
private theorem phase_height_num (k : Fin 18) : (phaseHeight k).val=k.val%2 := rfl

private def firstWidth (k : Fin 18) : ℕ := K (phaseHeight k)

private theorem width_at_least (k : Fin 18) : 4105 ≤ firstWidth k := by
  fin_cases k <;> decide

private theorem width_nondecreasing (k : Fin 18) : firstWidth k ≤ K k := by
  fin_cases k <;> decide

private theorem phase_shape (k : Fin 18) :
    trim (phaseHeight k)=997 ∧ localHeight (phaseHeight k)=2037+(phase k).val := by
  have fit := (phase k).isLt
  fin_cases k <;> decide

private theorem readout_even : ∀ k : Fin 18, localHeight k%2=0 →
    Shared2054.Readout.shift (localHeight k) ≤ Shared2054.Readout.shift (localHeight (phaseHeight k)) ∧
    Shared2054.Readout.shift (localHeight (phaseHeight k))+firstWidth k=4141 := by decide +kernel

private theorem readout_odd : ∀ k : Fin 18, localHeight k%2≠0 →
    Shared2055.Readout.shift (localHeight k) ≤ Shared2055.Readout.shift (localHeight (phaseHeight k)) ∧
    Shared2055.Readout.shift (localHeight (phaseHeight k))+firstWidth k=4141 := by decide +kernel

private theorem table_order (k : Fin 18) {v s : ℕ} (stage : v∈Icc 193 252) (room : s < firstWidth k) :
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
    have live := (Nat.add_lt_add_left room _).trans_eq fit
    simpa only [tables,ite_eq_left even,ite_eq_left even₀] using panel2054_monotone stage false _ _ before live
  · have odd₀ : localHeight (phaseHeight k)%2≠0 := by omega
    have ⟨order,fit⟩ := readout_odd k even
    have before := Nat.add_le_add_right order s
    have live := (Nat.add_lt_add_left room _).trans_eq fit
    simpa only [tables,ite_eq_right even,ite_eq_right odd₀] using panel2055_monotone stage false _ _ before live

private theorem unchanged (p : Fin 14) (k : Fin 18) :
    localFineTiles (firstWidth k) 0 198 (localHeight (phaseHeight k)+1) 997 252 (initialPair p)=
      localFineTiles (firstWidth k) 0 198 (localHeight k+1) (trim k) 252 (initialPair p) := by
  have fit := p.isLt
  have kfit := k.isLt
  have wide := width_at_least k
  unfold initialPair
  rw [fixed_pair_tiles (by omega) (by omega) (by unfold localHeight; omega)]
  rw [fixed_pair_tiles (by unfold trim; omega) (by omega) (by unfold localHeight trim; omega)]

private theorem tile_count (p : Fin 14) (k : Fin 18) :
    (localFineTiles (firstWidth k) 0 198 (localHeight (phaseHeight k)+1) 997 252 (initialPair p)).card ≤ 256 := by
  unfold localFineTiles initialPair
  refine (card_filter_le ..).trans ?_
  rw [card_product,Nat.card_Ico,Nat.card_Ico]
  exact Nat.mul_le_mul (by omega : _ ≤ 16) (by omega : _ ≤ 16)

private theorem paid_initial (k : Fin 18) (p : Fin 14) :
    paidInitialPair (phase k) p ≤
      boxWord (tables (phaseHeight k)) (firstWidth k) 198 (localHeight (phaseHeight k)+1) 997 (initialPair p) := by
  have proof : InitialPairCondition (phase k) p := by
    generalize hp : phase k = j
    fin_cases j
    · exact initialPair_first p
    · exact initialPair_second p
  unfold InitialPairCondition at proof
  change paidInitialPair (phase k) p ≤ boxWord (tables (phaseHeight k)) (K (phaseHeight k)) 198
    (localHeight (phaseHeight k)+1) (trim (phaseHeight k)) (initialPair p) at proof
  simpa only [(phase_shape k).1,firstWidth] using proof

private def initialGap (k : Fin 18) (p : Fin 14) : ℕ := 2594+4*(phase k).val-32*p.val

private def refundGrowth (k : Fin 18) (p : Fin 14) : ℝ := 1+(4*(trim k-997):ℕ)/(initialGap k p:ℕ)

private theorem diagonal_price (k : Fin 18) (p : Fin 14) :
    refundGrowth k p*(997*(paidInitialPair (phase k) p:ℝ)) ≤
      (trim k:ℝ)*boxWord (tables k) (K k) 198 (localHeight k+1) (trim k) (initialPair p)+256*trim k := by
  have fit := k.isLt
  have phaseFit := (phase k).isLt
  have step : (localHeight k+1-trim k) - (localHeight (phaseHeight k)+1-997)=trim k-997 := by
    simp only [localHeight,trim,phase_height_num]
    omega
  have later : localHeight (phaseHeight k)+1-997 ≤ localHeight k+1-trim k := by
    simp only [localHeight,trim,phase_height_num]
    omega
  have grow := boxWord_grows_from_initial (tables (phaseHeight k)) (b:=initialPair p)
    (K:=firstWidth k) (Z:=198) (cap:=initialGap k p) (by unfold initialGap; omega) (by unfold trim; omega)
    later (unchanged p k) (fun i live => by
      change i∈localFineTiles (firstWidth k) 0 198 (localHeight (phaseHeight k)+1) 997 252 (initialPair p) at live
      simp only [localFineTiles,mem_filter,mem_product,mem_Ico] at live
      have ll := live.1.1.1
      have rr := live.1.2.1
      simp only [max_le_iff] at ll rr
      unfold initialPair at ll rr
      unfold initialGap
      simp only [(phase_shape k).2]
      omega)
  rw [step] at grow
  have compare : boxWord (tables (phaseHeight k)) (firstWidth k) 198 (localHeight k+1) (trim k) (initialPair p) ≤
      boxWord (tables k) (K k) 198 (localHeight k+1) (trim k) (initialPair p) := by
    apply boxWord_mono
    · exact width_nondecreasing k
    · intro i live
      change i∈localFineTiles (firstWidth k) 0 198 (localHeight k+1) (trim k) 252 (initialPair p) at live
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
      (boxWord (tables (phaseHeight k)) (firstWidth k) 198 (localHeight (phaseHeight k)+1) 997 (initialPair p):ℝ) := by
    exact_mod_cast paid_initial k p
  have area : (boxWord (tables (phaseHeight k)) (firstWidth k) 198 (localHeight k+1) (trim k) (initialPair p):ℝ) ≤
      (boxWord (tables k) (K k) 198 (localHeight k+1) (trim k) (initialPair p):ℝ) := by exact_mod_cast compare
  have count : ((localFineTiles (firstWidth k) 0 198 (localHeight (phaseHeight k)+1) 997 252 (initialPair p)).card:ℝ) ≤ 256 := by
    exact_mod_cast tile_count p k
  unfold refundGrowth
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left paid (by norm_num)) (by positivity)
    _ ≤ _ := grow
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left area (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_right count (Nat.cast_nonneg _))

def frozenPairLower (k : Fin 18) : ℝ :=
  (∑ p : Fin 14, refundGrowth k p*(997*(paidInitialPair (phase k) p:ℝ)))-3584*trim k

theorem frozenPairLower_formula (k : Fin 18) :
    frozenPairLower k = (∑ p : Fin 14, (1+(4*(trim k-997):ℕ)/(2594+4*(k.val%2)-32*p.val:ℕ))*
      (997*(paidInitialPair ⟨k.val%2, Nat.mod_lt _ (by decide)⟩ p:ℝ)))-3584*trim k := by
  rfl

theorem frozen_pair_sum (k : Fin 18) : frozenPairLower k ≤
    (trim k:ℝ)*∑ p : Fin 14, (boxWord (tables k) (K k) 198 (localHeight k+1) (trim k) (initialPair p):ℝ) := by
  have total := sum_le_sum (s:=Finset.univ) (fun p (_ : p∈Finset.univ) => diagonal_price k p)
  rw [sum_add_distrib,←mul_sum] at total
  have adjust : (∑ _ : Fin 14, (256:ℝ)*trim k)=3584*trim k := by simp; ring
  rw [adjust] at total
  unfold frozenPairLower
  linarith only [total]

private def terminalPay (even : Bool) (p : Fin 14) : ℕ :=
  if even then #[255053980,951090708,859531355,773805159,693265805,617543409,546156983,478761296,414978441,354500616,297018461,242261587,189968925,139890084][p.val]!
  else #[254512388,948984854,857503779,771850410,691379094,615720085,544392859,477052279,413320783,352890692,295452881,240736931,188481597,138436499][p.val]!

private theorem terminalPaid (even : Bool) (p : Fin 14) :
    let k : Fin 18 := if even then 17 else 16
    terminalPay even p ≤ boxWord (tables k) (K k) 198 (localHeight k+1) (trim k) (initialPair p) := by
  cases even <;> fin_cases p <;> decide +kernel

private theorem terminal_sum (even : Bool) :
    (∑ p : Fin 14, terminalPay even p) = if even then 6813826809 else 6790715131 := by
  cases even <;> decide +kernel

private theorem terminal_bound (even : Bool) :
    let k : Fin 18 := if even then 17 else 16
    (if even then 6813826809 else 6790715131) ≤
      ∑ p : Fin 14, boxWord (tables k) (K k) 198 (localHeight k+1) (trim k) (initialPair p) := by
  rw [←terminal_sum even]
  exact sum_le_sum (s:=Finset.univ) (fun p _ => terminalPaid even p)

def physicalPairLower (k : Fin 18) : ℝ :=
  if k.val=17 then (trim k:ℝ)*6813826809
  else if k.val=16 then (trim k:ℝ)*6790715131
  else frozenPairLower k

theorem physical_pair_sum (k : Fin 18) : physicalPairLower k ≤
    (trim k:ℝ)*∑ p : Fin 14, (boxWord (tables k) (K k) 198 (localHeight k+1) (trim k) (initialPair p):ℝ) := by
  by_cases even : k.val=17
  · have point : k=(17:Fin 18) := Fin.ext even
    subst k
    have paid := terminal_bound true
    simp only [physicalPairLower, if_pos (by decide : (17:Fin 18).val=17), ←Nat.cast_sum]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast paid) (Nat.cast_nonneg _)
  by_cases odd : k.val=16
  · have point : k=(16:Fin 18) := Fin.ext odd
    subst k
    have paid := terminal_bound false
    simp only [physicalPairLower, if_neg (by decide : (16:Fin 18).val≠17),
      if_pos (by decide : (16:Fin 18).val=16), ←Nat.cast_sum]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast paid) (Nat.cast_nonneg _)
  rw [physicalPairLower,if_neg even,if_neg odd]
  exact frozen_pair_sum k

#print axioms frozen_pair_sum
#print axioms frozenPairLower_formula
#print axioms physical_pair_sum

end
end OppermannP2.AdaptiveD9CompactBand2037Through2055
