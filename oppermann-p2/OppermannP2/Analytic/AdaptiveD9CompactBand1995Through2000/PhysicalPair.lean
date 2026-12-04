import OppermannP2.Analytic.AdaptiveD9CompactBand1995Through2000.PhysicalPairArithmetic
import OppermannP2.Analytic.AdaptiveD9CompactBand1995Through2000.PhysicalMonotone

/-! Reuse just the initial diagonal box prices of each parity. -/

namespace OppermannP2.AdaptiveD9CompactBand1995Through2000

open Finset HalfTable FineD9 AdaptiveD9CompactPhysical
open AdaptiveD9BandPhysical (fixed_pair_tiles)
open HalfTable.Packed.AdaptiveD9CompactD3

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0

noncomputable section

private def phase (k : Fin 5) : Fin 2 := ⟨k.val%2,Nat.mod_lt _ (by decide)⟩
private def phaseHeight (k : Fin 5) : Fin 5 := ⟨(phase k).val,by have fit := (phase k).isLt; omega⟩
private theorem phase_height_num (k : Fin 5) : (phaseHeight k).val=k.val%2 := rfl

private def firstWidth (k : Fin 5) : ℕ := K (phaseHeight k)

private theorem width_at_least (k : Fin 5) : 4021 ≤ firstWidth k := by
  fin_cases k <;> decide

private theorem width_nondecreasing (k : Fin 5) : firstWidth k ≤ K k := by
  fin_cases k <;> decide

private theorem phase_shape (k : Fin 5) :
    trim (phaseHeight k)=977 ∧ localHeight (phaseHeight k)=1995+(phase k).val := by
  have fit := (phase k).isLt
  fin_cases k <;> decide

private theorem readout_even : ∀ k : Fin 5, localHeight k%2=0 →
    Shared2000.Readout.shift (localHeight k) ≤ Shared2000.Readout.shift (localHeight (phaseHeight k)) ∧
    Shared2000.Readout.shift (localHeight (phaseHeight k))+firstWidth k=4033 := by decide +kernel

private theorem readout_odd : ∀ k : Fin 5, localHeight k%2≠0 →
    Shared1999.Readout.shift (localHeight k) ≤ Shared1999.Readout.shift (localHeight (phaseHeight k)) ∧
    Shared1999.Readout.shift (localHeight (phaseHeight k))+firstWidth k=4029 := by decide +kernel

private theorem table_order (k : Fin 5) {v s : ℕ} (stage : v∈Icc 193 252) (room : s < firstWidth k) :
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
    simpa only [tables,ite_eq_left even,ite_eq_left even₀] using panel2000_monotone stage false _ _ before live
  · have odd₀ : localHeight (phaseHeight k)%2≠0 := by omega
    have ⟨order,fit⟩ := readout_odd k even
    have before := Nat.add_le_add_right order s
    have live := (Nat.add_lt_add_left room _).trans_eq fit
    simpa only [tables,ite_eq_right even,ite_eq_right odd₀] using panel1999_monotone stage false _ _ before live

private theorem unchanged (p : Fin 15) (k : Fin 5) :
    localFineTiles (firstWidth k) 0 194 (localHeight (phaseHeight k)+1) 977 252 (initialPair p)=
      localFineTiles (firstWidth k) 0 194 (localHeight k+1) (trim k) 252 (initialPair p) := by
  have fit := p.isLt
  have kfit := k.isLt
  have wide := width_at_least k
  unfold initialPair
  rw [fixed_pair_tiles (by omega) (by omega) (by unfold localHeight; omega)]
  rw [fixed_pair_tiles (by unfold trim; omega) (by omega) (by unfold localHeight trim; omega)]

private theorem tile_count (p : Fin 15) (k : Fin 5) :
    (localFineTiles (firstWidth k) 0 194 (localHeight (phaseHeight k)+1) 977 252 (initialPair p)).card ≤ 256 := by
  unfold localFineTiles initialPair
  refine (card_filter_le ..).trans ?_
  rw [card_product,Nat.card_Ico,Nat.card_Ico]
  exact Nat.mul_le_mul (by omega : _ ≤ 16) (by omega : _ ≤ 16)

private theorem paid_initial (k : Fin 5) (p : Fin 15) :
    paidInitialPair (phase k) p ≤
      boxWord (tables (phaseHeight k)) (firstWidth k) 194 (localHeight (phaseHeight k)+1) 977 (initialPair p) := by
  have proof : InitialPairCondition (phase k) p := by
    generalize hp : phase k = j
    fin_cases j
    · exact initialPair_first p
    · exact initialPair_second p
  unfold InitialPairCondition at proof
  change paidInitialPair (phase k) p ≤ boxWord (tables (phaseHeight k)) (K (phaseHeight k)) 194
    (localHeight (phaseHeight k)+1) (trim (phaseHeight k)) (initialPair p) at proof
  simpa only [(phase_shape k).1,firstWidth] using proof

private def initialGap (k : Fin 5) (p : Fin 15) : ℕ := 2538+4*(phase k).val-32*p.val

private def refundGrowth (k : Fin 5) (p : Fin 15) : ℝ := 1+(4*(trim k-977):ℕ)/(initialGap k p:ℕ)

private theorem diagonal_price (k : Fin 5) (p : Fin 15) :
    refundGrowth k p*(977*(paidInitialPair (phase k) p:ℝ)) ≤
      (trim k:ℝ)*boxWord (tables k) (K k) 194 (localHeight k+1) (trim k) (initialPair p)+256*trim k := by
  have fit := k.isLt
  have phaseFit := (phase k).isLt
  have step : (localHeight k+1-trim k) - (localHeight (phaseHeight k)+1-977)=trim k-977 := by
    simp only [localHeight,trim,phase_height_num]
    omega
  have later : localHeight (phaseHeight k)+1-977 ≤ localHeight k+1-trim k := by
    simp only [localHeight,trim,phase_height_num]
    omega
  have grow := boxWord_grows_from_initial (tables (phaseHeight k)) (b:=initialPair p)
    (K:=firstWidth k) (Z:=194) (cap:=initialGap k p) (by unfold initialGap; omega) (by unfold trim; omega)
    later (unchanged p k) (fun i live => by
      change i∈localFineTiles (firstWidth k) 0 194 (localHeight (phaseHeight k)+1) 977 252 (initialPair p) at live
      simp only [localFineTiles,mem_filter,mem_product,mem_Ico] at live
      have ll := live.1.1.1
      have rr := live.1.2.1
      simp only [max_le_iff] at ll rr
      unfold initialPair at ll rr
      unfold initialGap
      simp only [(phase_shape k).2]
      omega)
  rw [step] at grow
  have compare : boxWord (tables (phaseHeight k)) (firstWidth k) 194 (localHeight k+1) (trim k) (initialPair p) ≤
      boxWord (tables k) (K k) 194 (localHeight k+1) (trim k) (initialPair p) := by
    apply boxWord_mono
    · exact width_nondecreasing k
    · intro i live
      change i∈localFineTiles (firstWidth k) 0 194 (localHeight k+1) (trim k) 252 (initialPair p) at live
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
      (boxWord (tables (phaseHeight k)) (firstWidth k) 194 (localHeight (phaseHeight k)+1) 977 (initialPair p):ℝ) := by
    exact_mod_cast paid_initial k p
  have area : (boxWord (tables (phaseHeight k)) (firstWidth k) 194 (localHeight k+1) (trim k) (initialPair p):ℝ) ≤
      (boxWord (tables k) (K k) 194 (localHeight k+1) (trim k) (initialPair p):ℝ) := by exact_mod_cast compare
  have count : ((localFineTiles (firstWidth k) 0 194 (localHeight (phaseHeight k)+1) 977 252 (initialPair p)).card:ℝ) ≤ 256 := by
    exact_mod_cast tile_count p k
  unfold refundGrowth
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left paid (by norm_num)) (by positivity)
    _ ≤ _ := grow
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left area (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_right count (Nat.cast_nonneg _))

def frozenPairLower (k : Fin 5) : ℝ :=
  (∑ p : Fin 15, refundGrowth k p*(977*(paidInitialPair (phase k) p:ℝ)))-3840*trim k

theorem frozenPairLower_formula (k : Fin 5) :
    frozenPairLower k = (∑ p : Fin 15, (1+(4*(trim k-977):ℕ)/(2538+4*(k.val%2)-32*p.val:ℕ))*
      (977*(paidInitialPair ⟨k.val%2, Nat.mod_lt _ (by decide)⟩ p:ℝ)))-3840*trim k := by
  rfl

theorem frozen_pair_sum (k : Fin 5) : frozenPairLower k ≤
    (trim k:ℝ)*∑ p : Fin 15, (boxWord (tables k) (K k) 194 (localHeight k+1) (trim k) (initialPair p):ℝ) := by
  have total := sum_le_sum (s:=Finset.univ) (fun p (_ : p∈Finset.univ) => diagonal_price k p)
  rw [sum_add_distrib,←mul_sum] at total
  have adjust : (∑ _ : Fin 15, (256:ℝ)*trim k)=3840*trim k := by simp; ring
  rw [adjust] at total
  unfold frozenPairLower
  linarith only [total]

private def terminalPay (even : Bool) (p : Fin 15) : ℕ :=
  if even then #[261875225,973735289,876437675,785233883,699756355,619369807,543693441,472250299,404687081,340625551,279751061,221751353,166348980,113276462,62270111][p.val]!
  else #[261775273,973445993,876299382,785239509,699899736,619645625,544097153,472778092,405335880,341392941,280635014,222750129,167461487,114502772,63611120][p.val]!

private theorem terminalPaid (even : Bool) (p : Fin 15) :
    let k : Fin 5 := if even then 3 else 4
    terminalPay even p ≤ boxWord (tables k) (K k) 194 (localHeight k+1) (trim k) (initialPair p) := by
  cases even <;> fin_cases p <;> decide +kernel

private theorem terminal_sum (even : Bool) :
    (∑ p : Fin 15, terminalPay even p) = if even then 6821062573 else 6828870106 := by
  cases even <;> decide +kernel

private theorem terminal_bound (even : Bool) :
    let k : Fin 5 := if even then 3 else 4
    (if even then 6821062573 else 6828870106) ≤
      ∑ p : Fin 15, boxWord (tables k) (K k) 194 (localHeight k+1) (trim k) (initialPair p) := by
  rw [←terminal_sum even]
  exact sum_le_sum (s:=Finset.univ) (fun p _ => terminalPaid even p)

def physicalPairLower (k : Fin 5) : ℝ :=
  if k.val=3 then (trim k:ℝ)*6821062573
  else if k.val=4 then (trim k:ℝ)*6828870106
  else frozenPairLower k

theorem physical_pair_sum (k : Fin 5) : physicalPairLower k ≤
    (trim k:ℝ)*∑ p : Fin 15, (boxWord (tables k) (K k) 194 (localHeight k+1) (trim k) (initialPair p):ℝ) := by
  by_cases even : k.val=3
  · have point : k=(3:Fin 5) := Fin.ext even
    subst k
    have paid := terminal_bound true
    simp only [physicalPairLower, if_pos (by decide : (3:Fin 5).val=3), ←Nat.cast_sum]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast paid) (Nat.cast_nonneg _)
  by_cases odd : k.val=4
  · have point : k=(4:Fin 5) := Fin.ext odd
    subst k
    have paid := terminal_bound false
    simp only [physicalPairLower, if_neg (by decide : (4:Fin 5).val≠3),
      if_pos (by decide : (4:Fin 5).val=4), ←Nat.cast_sum]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast paid) (Nat.cast_nonneg _)
  rw [physicalPairLower,if_neg even,if_neg odd]
  exact frozen_pair_sum k

#print axioms frozen_pair_sum
#print axioms frozenPairLower_formula
#print axioms physical_pair_sum

end
end OppermannP2.AdaptiveD9CompactBand1995Through2000
