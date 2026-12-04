import OppermannP2.Analytic.AdaptiveD9CompactBand2008Through2021.PhysicalPairArithmetic
import OppermannP2.Analytic.AdaptiveD9CompactBand2008Through2021.PhysicalMonotone

/-! Reuse just the initial diagonal box prices of each parity. -/

namespace OppermannP2.AdaptiveD9CompactBand2008Through2021

open Finset HalfTable FineD9 AdaptiveD9CompactPhysical
open AdaptiveD9BandPhysical (fixed_pair_tiles)
open HalfTable.Packed.AdaptiveD9CompactD3

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0

noncomputable section

private def phase (k : Fin 13) : Fin 2 := ⟨k.val%2,Nat.mod_lt _ (by decide)⟩
private def phaseHeight (k : Fin 13) : Fin 13 := ⟨(phase k).val,by have fit := (phase k).isLt; omega⟩
private theorem phase_height_num (k : Fin 13) : (phaseHeight k).val=k.val%2 := rfl

private theorem phase_shape (k : Fin 13) :
    trim (phaseHeight k)=983 ∧ localHeight (phaseHeight k)=2008+(phase k).val ∧ K (phaseHeight k)=4049 := by
  have fit := (phase k).isLt
  fin_cases k <;> decide

private theorem readout_even : ∀ k : Fin 13, localHeight k%2=0 →
    Shared2020.Readout.shift (localHeight k) ≤ Shared2020.Readout.shift (localHeight (phaseHeight k)) ∧
    Shared2020.Readout.shift (localHeight (phaseHeight k)) ≤ 24 := by decide +kernel

private theorem readout_odd : ∀ k : Fin 13, localHeight k%2≠0 →
    Shared2021.Readout.shift (localHeight k) ≤ Shared2021.Readout.shift (localHeight (phaseHeight k)) ∧
    Shared2021.Readout.shift (localHeight (phaseHeight k)) ≤ 24 := by decide +kernel

private theorem table_order (k : Fin 13) {v s : ℕ} (stage : v∈Icc 193 252) (room : s<4049) :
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
    simpa only [tables,ite_eq_left even,ite_eq_left even₀] using panel2020_monotone stage false _ _ before live
  · have odd₀ : localHeight (phaseHeight k)%2≠0 := by omega
    have ⟨order,fit⟩ := readout_odd k even
    have before := Nat.add_le_add_right order s
    have live := Nat.add_lt_add_of_le_of_lt fit room
    simpa only [tables,ite_eq_right even,ite_eq_right odd₀] using panel2021_monotone stage false _ _ before live

private theorem unchanged (p : Fin 14) (k : Fin 13) :
    localFineTiles 4049 0 196 (localHeight (phaseHeight k)+1) 983 252 (initialPair p)=
      localFineTiles 4049 0 196 (localHeight k+1) (trim k) 252 (initialPair p) := by
  have fit := p.isLt
  have kfit := k.isLt
  unfold initialPair
  rw [fixed_pair_tiles (by omega) (by omega) (by unfold localHeight; omega)]
  rw [fixed_pair_tiles (by unfold trim; omega) (by omega) (by unfold localHeight trim; omega)]

private theorem tile_count (p : Fin 14) (k : Fin 13) :
    (localFineTiles 4049 0 196 (localHeight (phaseHeight k)+1) 983 252 (initialPair p)).card ≤ 256 := by
  unfold localFineTiles initialPair
  refine (card_filter_le ..).trans ?_
  rw [card_product,Nat.card_Ico,Nat.card_Ico]
  exact Nat.mul_le_mul (by omega : _ ≤ 16) (by omega : _ ≤ 16)

private theorem paid_initial (k : Fin 13) (p : Fin 14) :
    paidInitialPair (phase k) p ≤
      boxWord (tables (phaseHeight k)) 4049 196 (localHeight (phaseHeight k)+1) 983 (initialPair p) := by
  have proof : InitialPairCondition (phase k) p := by
    generalize hp : phase k = j
    fin_cases j
    · exact initialPair_first p
    · exact initialPair_second p
  unfold InitialPairCondition at proof
  change paidInitialPair (phase k) p ≤ boxWord (tables (phaseHeight k)) (K (phaseHeight k)) 196
    (localHeight (phaseHeight k)+1) (trim (phaseHeight k)) (initialPair p) at proof
  simpa only [(phase_shape k).1,(phase_shape k).2.2] using proof

private def initialGap (k : Fin 13) (p : Fin 14) : ℕ := 2534+4*(phase k).val-32*p.val

private def refundGrowth (k : Fin 13) (p : Fin 14) : ℝ := 1+(4*(trim k-983):ℕ)/(initialGap k p:ℕ)

private theorem diagonal_price (k : Fin 13) (p : Fin 14) :
    refundGrowth k p*(983*(paidInitialPair (phase k) p:ℝ)) ≤
      (trim k:ℝ)*boxWord (tables k) (K k) 196 (localHeight k+1) (trim k) (initialPair p)+256*trim k := by
  have fit := k.isLt
  have phaseFit := (phase k).isLt
  have step : (localHeight k+1-trim k) - (localHeight (phaseHeight k)+1-983)=trim k-983 := by
    simp only [localHeight,trim,phase_height_num]
    omega
  have later : localHeight (phaseHeight k)+1-983 ≤ localHeight k+1-trim k := by
    simp only [localHeight,trim,phase_height_num]
    omega
  have grow := boxWord_grows_from_initial (tables (phaseHeight k)) (b:=initialPair p)
    (K:=4049) (Z:=196) (cap:=initialGap k p) (by unfold initialGap; omega) (by unfold trim; omega)
    later (unchanged p k) (fun i live => by
      change i∈localFineTiles 4049 0 196 (localHeight (phaseHeight k)+1) 983 252 (initialPair p) at live
      simp only [localFineTiles,mem_filter,mem_product,mem_Ico] at live
      have ll := live.1.1.1
      have rr := live.1.2.1
      simp only [max_le_iff] at ll rr
      unfold initialPair at ll rr
      unfold initialGap
      simp only [(phase_shape k).2.1]
      omega)
  rw [step] at grow
  have compare : boxWord (tables (phaseHeight k)) 4049 196 (localHeight k+1) (trim k) (initialPair p) ≤
      boxWord (tables k) (K k) 196 (localHeight k+1) (trim k) (initialPair p) := by
    apply boxWord_mono
    · unfold K
      split
      · unfold Shared2020.Readout.shift AnchoredSeed.offset localHeight
        omega
      · rename_i odd
        unfold Shared2021.Readout.shift AnchoredSeed.offset localHeight at *
        omega
    · intro i live
      change i∈localFineTiles 4049 0 196 (localHeight k+1) (trim k) 252 (initialPair p) at live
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
      (boxWord (tables (phaseHeight k)) 4049 196 (localHeight (phaseHeight k)+1) 983 (initialPair p):ℝ) := by
    exact_mod_cast paid_initial k p
  have area : (boxWord (tables (phaseHeight k)) 4049 196 (localHeight k+1) (trim k) (initialPair p):ℝ) ≤
      (boxWord (tables k) (K k) 196 (localHeight k+1) (trim k) (initialPair p):ℝ) := by exact_mod_cast compare
  have count : ((localFineTiles 4049 0 196 (localHeight (phaseHeight k)+1) 983 252 (initialPair p)).card:ℝ) ≤ 256 := by
    exact_mod_cast tile_count p k
  unfold refundGrowth
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left paid (by norm_num)) (by positivity)
    _ ≤ _ := grow
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left area (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_right count (Nat.cast_nonneg _))

def frozenPairLower (k : Fin 13) : ℝ :=
  (∑ p : Fin 14, refundGrowth k p*(983*(paidInitialPair (phase k) p:ℝ)))-3584*trim k

theorem frozenPairLower_formula (k : Fin 13) :
    frozenPairLower k = (∑ p : Fin 14, (1+(4*(trim k-983):ℕ)/(2534+4*(localHeight k%2)-32*p.val:ℕ))*
      (983*(paidInitialPair ⟨localHeight k%2, Nat.mod_lt _ (by decide)⟩ p:ℝ)))-3584*trim k := by
  have parity : (phase k).val=localHeight k%2 := by
    change k.val%2=(2008+k.val)%2
    omega
  unfold frozenPairLower refundGrowth initialGap
  have same : phase k = ⟨localHeight k%2,Nat.mod_lt _ (by decide)⟩ := Fin.ext parity
  rw [same]

theorem frozen_pair_sum (k : Fin 13) : frozenPairLower k ≤
    (trim k:ℝ)*∑ p : Fin 14, (boxWord (tables k) (K k) 196 (localHeight k+1) (trim k) (initialPair p):ℝ) := by
  have total := sum_le_sum (s:=Finset.univ) (fun p (_ : p∈Finset.univ) => diagonal_price k p)
  rw [sum_add_distrib,←mul_sum] at total
  have adjust : (∑ _ : Fin 14, (256:ℝ)*trim k)=3584*trim k := by simp; ring
  rw [adjust] at total
  unfold frozenPairLower
  linarith only [total]

private def terminalPay (even : Bool) (p : Fin 14) : ℕ :=
  if even then #[1005104576,907521792,816077915,730412063,649883765,574116267,502630498,
    435076087,371074564,310313603,252481951,197304844,144517745,93863402][p.val]!
  else #[1005461688,907729530,816143396,730341599,649682987,573790043,502183068,
    434511002,370394838,309521631,251579289,196292221,143395513,92631581][p.val]!

private theorem terminalPaid (even : Bool) (p : Fin 14) :
    let k : Fin 13 := if even then 12 else 11
    terminalPay even p ≤ boxWord (tables k) (K k) 196 (localHeight k+1) (trim k) (initialPair p) := by
  cases even <;> fin_cases p <;> decide +kernel

private theorem terminal_sum (even : Bool) :
    (∑ p : Fin 14, terminalPay even p) = if even then 6990379072 else 6983658386 := by
  cases even <;> decide +kernel

private theorem terminal_bound (even : Bool) :
    let k : Fin 13 := if even then 12 else 11
    (if even then 6990379072 else 6983658386) ≤
      ∑ p : Fin 14, boxWord (tables k) (K k) 196 (localHeight k+1) (trim k) (initialPair p) := by
  rw [←terminal_sum even]
  exact sum_le_sum (s:=Finset.univ) (fun p _ => terminalPaid even p)

def physicalPairLower (k : Fin 13) : ℝ :=
  if k.val=12 then (trim k:ℝ)*6990379072
  else if k.val=11 then (trim k:ℝ)*6983658386
  else frozenPairLower k

theorem physical_pair_sum (k : Fin 13) : physicalPairLower k ≤
    (trim k:ℝ)*∑ p : Fin 14, (boxWord (tables k) (K k) 196 (localHeight k+1) (trim k) (initialPair p):ℝ) := by
  by_cases even : k.val=12
  · have point : k=(12:Fin 13) := Fin.ext even
    subst k
    have paid := terminal_bound true
    simp only [physicalPairLower, if_pos (by decide : (12:Fin 13).val=12), ←Nat.cast_sum]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast paid) (Nat.cast_nonneg _)
  by_cases odd : k.val=11
  · have point : k=(11:Fin 13) := Fin.ext odd
    subst k
    have paid := terminal_bound false
    simp only [physicalPairLower, if_neg (by decide : (11:Fin 13).val≠12),
      if_pos (by decide : (11:Fin 13).val=11), ←Nat.cast_sum]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast paid) (Nat.cast_nonneg _)
  rw [physicalPairLower,if_neg even,if_neg odd]
  exact frozen_pair_sum k

#print axioms frozen_pair_sum
#print axioms frozenPairLower_formula
#print axioms physical_pair_sum

end
end OppermannP2.AdaptiveD9CompactBand2008Through2021
