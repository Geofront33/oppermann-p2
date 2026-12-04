import OppermannP2.Analytic.AdaptiveD9CompactBand1976Through1980.PhysicalPairArithmetic
import OppermannP2.Analytic.AdaptiveD9CompactBand1976Through1980.PhysicalMonotone

/-! Reuse just the initial diagonal box prices of each parity. -/

namespace OppermannP2.AdaptiveD9CompactBand1976Through1980

open Finset HalfTable FineD9 AdaptiveD9CompactPhysical
open AdaptiveD9BandPhysical (fixed_pair_tiles)
open HalfTable.Packed.AdaptiveD9CompactD3

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0

noncomputable section

private def phase (k : Fin 4) : Fin 2 := ⟨k.val%2,Nat.mod_lt _ (by decide)⟩
private def phaseHeight (k : Fin 4) : Fin 4 := ⟨(phase k).val,by have fit := (phase k).isLt; omega⟩
private theorem phase_height_num (k : Fin 4) : (phaseHeight k).val=k.val%2 := rfl

private def firstWidth (k : Fin 4) : ℕ := K (phaseHeight k)

private theorem width_at_least (k : Fin 4) : 3985 ≤ firstWidth k := by
  fin_cases k <;> decide

private theorem width_nondecreasing (k : Fin 4) : firstWidth k ≤ K k := by
  fin_cases k <;> decide

private theorem phase_shape (k : Fin 4) :
    trim (phaseHeight k)=968 ∧ localHeight (phaseHeight k)=1976+(phase k).val := by
  have fit := (phase k).isLt
  fin_cases k <;> decide

private theorem readout_even : ∀ k : Fin 4, localHeight k%2=0 →
    Shared1980.Readout.shift (localHeight k) ≤ Shared1980.Readout.shift (localHeight (phaseHeight k)) ∧
    Shared1980.Readout.shift (localHeight (phaseHeight k))+firstWidth k=3993 := by decide +kernel

private theorem readout_odd : ∀ k : Fin 4, localHeight k%2≠0 →
    Shared1979.Readout.shift (localHeight k) ≤ Shared1979.Readout.shift (localHeight (phaseHeight k)) ∧
    Shared1979.Readout.shift (localHeight (phaseHeight k))+firstWidth k=3989 := by decide +kernel

private theorem table_order (k : Fin 4) {v s : ℕ} (stage : v∈Icc 192 252) (room : s < firstWidth k) :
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
    simpa only [tables,ite_eq_left even,ite_eq_left even₀] using panel1980_monotone stage false _ _ before live
  · have odd₀ : localHeight (phaseHeight k)%2≠0 := by omega
    have ⟨order,fit⟩ := readout_odd k even
    have before := Nat.add_le_add_right order s
    have live := (Nat.add_lt_add_left room _).trans_eq fit
    simpa only [tables,ite_eq_right even,ite_eq_right odd₀] using panel1979_monotone stage false _ _ before live

private theorem unchanged (p : Fin 15) (k : Fin 4) :
    localFineTiles (firstWidth k) 0 192 (localHeight (phaseHeight k)+1) 968 252 (initialPair p)=
      localFineTiles (firstWidth k) 0 192 (localHeight k+1) (trim k) 252 (initialPair p) := by
  have fit := p.isLt
  have kfit := k.isLt
  have wide := width_at_least k
  unfold initialPair
  rw [fixed_pair_tiles (by omega) (by omega) (by unfold localHeight; omega)]
  rw [fixed_pair_tiles (by unfold trim; omega) (by omega) (by unfold localHeight trim; omega)]

private theorem tile_count (p : Fin 15) (k : Fin 4) :
    (localFineTiles (firstWidth k) 0 192 (localHeight (phaseHeight k)+1) 968 252 (initialPair p)).card ≤ 256 := by
  unfold localFineTiles initialPair
  refine (card_filter_le ..).trans ?_
  rw [card_product,Nat.card_Ico,Nat.card_Ico]
  exact Nat.mul_le_mul (by omega : _ ≤ 16) (by omega : _ ≤ 16)

private theorem paid_initial (k : Fin 4) (p : Fin 15) :
    paidInitialPair (phase k) p ≤
      boxWord (tables (phaseHeight k)) (firstWidth k) 192 (localHeight (phaseHeight k)+1) 968 (initialPair p) := by
  have proof : InitialPairCondition (phase k) p := by
    generalize hp : phase k = j
    fin_cases j
    · exact initialPair_first p
    · exact initialPair_second p
  unfold InitialPairCondition at proof
  change paidInitialPair (phase k) p ≤ boxWord (tables (phaseHeight k)) (K (phaseHeight k)) 192
    (localHeight (phaseHeight k)+1) (trim (phaseHeight k)) (initialPair p) at proof
  simpa only [(phase_shape k).1,firstWidth] using proof

private def initialGap (k : Fin 4) (p : Fin 15) : ℕ := 2498+4*(phase k).val-32*p.val

private def refundGrowth (k : Fin 4) (p : Fin 15) : ℝ := 1+(4*(trim k-968):ℕ)/(initialGap k p:ℕ)

private theorem diagonal_price (k : Fin 4) (p : Fin 15) :
    refundGrowth k p*(968*(paidInitialPair (phase k) p:ℝ)) ≤
      (trim k:ℝ)*boxWord (tables k) (K k) 192 (localHeight k+1) (trim k) (initialPair p)+256*trim k := by
  have fit := k.isLt
  have phaseFit := (phase k).isLt
  have step : (localHeight k+1-trim k) - (localHeight (phaseHeight k)+1-968)=trim k-968 := by
    simp only [localHeight,trim,phase_height_num]
    omega
  have later : localHeight (phaseHeight k)+1-968 ≤ localHeight k+1-trim k := by
    simp only [localHeight,trim,phase_height_num]
    omega
  have grow := boxWord_grows_from_initial (tables (phaseHeight k)) (b:=initialPair p)
    (K:=firstWidth k) (Z:=192) (cap:=initialGap k p) (by unfold initialGap; omega) (by unfold trim; omega)
    later (unchanged p k) (fun i live => by
      change i∈localFineTiles (firstWidth k) 0 192 (localHeight (phaseHeight k)+1) 968 252 (initialPair p) at live
      simp only [localFineTiles,mem_filter,mem_product,mem_Ico] at live
      have ll := live.1.1.1
      have rr := live.1.2.1
      simp only [max_le_iff] at ll rr
      unfold initialPair at ll rr
      unfold initialGap
      simp only [(phase_shape k).2]
      omega)
  rw [step] at grow
  have compare : boxWord (tables (phaseHeight k)) (firstWidth k) 192 (localHeight k+1) (trim k) (initialPair p) ≤
      boxWord (tables k) (K k) 192 (localHeight k+1) (trim k) (initialPair p) := by
    apply boxWord_mono
    · exact width_nondecreasing k
    · intro i live
      change i∈localFineTiles (firstWidth k) 0 192 (localHeight k+1) (trim k) 252 (initialPair p) at live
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
      (boxWord (tables (phaseHeight k)) (firstWidth k) 192 (localHeight (phaseHeight k)+1) 968 (initialPair p):ℝ) := by
    exact_mod_cast paid_initial k p
  have area : (boxWord (tables (phaseHeight k)) (firstWidth k) 192 (localHeight k+1) (trim k) (initialPair p):ℝ) ≤
      (boxWord (tables k) (K k) 192 (localHeight k+1) (trim k) (initialPair p):ℝ) := by exact_mod_cast compare
  have count : ((localFineTiles (firstWidth k) 0 192 (localHeight (phaseHeight k)+1) 968 252 (initialPair p)).card:ℝ) ≤ 256 := by
    exact_mod_cast tile_count p k
  unfold refundGrowth
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left paid (by norm_num)) (by positivity)
    _ ≤ _ := grow
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left area (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_right count (Nat.cast_nonneg _))

def frozenPairLower (k : Fin 4) : ℝ :=
  (∑ p : Fin 15, refundGrowth k p*(968*(paidInitialPair (phase k) p:ℝ)))-3840*trim k

theorem frozenPairLower_formula (k : Fin 4) :
    frozenPairLower k = (∑ p : Fin 15, (1+(4*(trim k-968):ℕ)/(2498+4*(k.val%2)-32*p.val:ℕ))*
      (968*(paidInitialPair ⟨k.val%2, Nat.mod_lt _ (by decide)⟩ p:ℝ)))-3840*trim k := by
  rfl

theorem frozen_pair_sum (k : Fin 4) : frozenPairLower k ≤
    (trim k:ℝ)*∑ p : Fin 15, (boxWord (tables k) (K k) 192 (localHeight k+1) (trim k) (initialPair p):ℝ) := by
  have total := sum_le_sum (s:=Finset.univ) (fun p (_ : p∈Finset.univ) => diagonal_price k p)
  rw [sum_add_distrib,←mul_sum] at total
  have adjust : (∑ _ : Fin 15, (256:ℝ)*trim k)=3840*trim k := by simp; ring
  rw [adjust] at total
  unfold frozenPairLower
  linarith only [total]

private def terminalPay (even : Bool) (p : Fin 15) : ℕ :=
  if even then #[1044701163,941051950,844330612,753641819,668612794,588614942,513264768,442088713,374731706,310817130,250028881,192054667,136614770,83437979,32256098][p.val]!
  else #[1047079525,943337474,846529970,755760695,670657034,590589745,515175285,443939732,376527964,312562838,251727862,193710467,138231444,85019726,33807142][p.val]!

private theorem terminalPaid (even : Bool) (p : Fin 15) :
    let k : Fin 4 := if even then 2 else 3
    terminalPay even p ≤ boxWord (tables k) (K k) 192 (localHeight k+1) (trim k) (initialPair p) := by
  cases even <;> fin_cases p <;> decide +kernel

private theorem terminal_sum (even : Bool) :
    (∑ p : Fin 15, terminalPay even p) = if even then 7176247992 else 7204656903 := by
  cases even <;> decide +kernel

private theorem terminal_bound (even : Bool) :
    let k : Fin 4 := if even then 2 else 3
    (if even then 7176247992 else 7204656903) ≤
      ∑ p : Fin 15, boxWord (tables k) (K k) 192 (localHeight k+1) (trim k) (initialPair p) := by
  rw [←terminal_sum even]
  exact sum_le_sum (s:=Finset.univ) (fun p _ => terminalPaid even p)

def physicalPairLower (k : Fin 4) : ℝ :=
  if k.val=2 then (trim k:ℝ)*7176247992
  else if k.val=3 then (trim k:ℝ)*7204656903
  else frozenPairLower k

theorem physical_pair_sum (k : Fin 4) : physicalPairLower k ≤
    (trim k:ℝ)*∑ p : Fin 15, (boxWord (tables k) (K k) 192 (localHeight k+1) (trim k) (initialPair p):ℝ) := by
  by_cases even : k.val=2
  · have point : k=(2:Fin 4) := Fin.ext even
    subst k
    have paid := terminal_bound true
    simp only [physicalPairLower, if_pos (by decide : (2:Fin 4).val=2), ←Nat.cast_sum]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast paid) (Nat.cast_nonneg _)
  by_cases odd : k.val=3
  · have point : k=(3:Fin 4) := Fin.ext odd
    subst k
    have paid := terminal_bound false
    simp only [physicalPairLower, if_neg (by decide : (3:Fin 4).val≠2),
      if_pos (by decide : (3:Fin 4).val=3), ←Nat.cast_sum]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast paid) (Nat.cast_nonneg _)
  rw [physicalPairLower,if_neg even,if_neg odd]
  exact frozen_pair_sum k

#print axioms frozen_pair_sum
#print axioms frozenPairLower_formula
#print axioms physical_pair_sum

end
end OppermannP2.AdaptiveD9CompactBand1976Through1980
