import OppermannP2.Analytic.AdaptiveD9IntegratedReciprocal

/-! Two lower reciprocal moments of a whole prime bit. The same
explicit error pays all sixteen fine bins. -/

namespace OppermannP2.D8RightMoments

open Finset Real LegendreP2
open LegendreP2.DusartReduction
open LegendreP2.DyadicPrimeMass (log_bounds)
open FinePrimeMass (boundary)
open HalfTable (scale)
open private round_div from OppermannP2.Analytic.PrimeMass

noncomputable section

set_option Elab.async false
set_option maxHeartbeats 500000

/-- The whole-bit upper bound on each fine-bin reciprocal error. -/
def error (q : ℕ) : ℝ := 63*(16*(q:ℝ)+15)/(16000*(2:ℝ)^(q/2:ℕ))

/-- The directed common error used by the numerical replay. -/
def errorWord (q : ℕ) : ℕ :=
  Elementary.up (63*(16*q+15)*scale) (16000*2^(q/2)) + 2

theorem error_le_word (q : ℕ) : error q ≤ (errorWord q:ℝ)/scale := by
  have out := (round_div (63*(16*q+15)*scale) (16000*2^(q/2)) (by positivity)).2
  have sp : 0 < (scale:ℝ) := by norm_num [scale]
  apply (le_div_iff₀ sp).mpr
  unfold error errorWord
  push_cast at out ⊢
  calc
    _ = 63*(16*(q:ℝ)+15)*scale/(16000*(2:ℝ)^(q/2:ℕ)) := by ring
    _ ≤ _ := by linarith only [out]

private def fine (q j : ℕ) : ℝ :=
  ∑ p ∈ FinePrimeMass.block (16*q+j) (16*q+j+1), (p:ℝ)⁻¹

private theorem linear_reciprocal {b u : ℝ} (bp : 0 < b) (un : 0 ≤ u) :
    1/b-u/b^2 ≤ 1/(b+u) := by
  have pos : 0 < b+u := by positivity
  field_simp [bp.ne', pos.ne']
  nlinarith only [sq_nonneg u]

private theorem fine_lower {q j : ℕ} (lo : 48 ≤ q) (hj : j < 16) :
    1/(16*(q:ℝ)) - ((j:ℝ)+1/2)/(16*(q:ℝ))^2 - (errorWord q:ℝ)/scale ≤ fine q j := by
  let k := 16*q+j
  have kp : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by dsimp [k]; omega)
  have qpos : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
  have small (p : ℕ) : (0:ℝ) ≤ (p:ℝ) := Nat.cast_nonneg _
  let a := boundary k
  let b := boundary (k+1)
  have grow : a ≤ b := FineD9.boundary_mono (Nat.le_succ k)
  have geom := FinePrimeMass.block_geometry (show k < k+1 by omega) (by omega)
    (show 26 ≤ 69*k/1600 by dsimp [k]; omega)
  have rat : log (log b)-log (log a) = log (1+1/(k:ℝ)) := by
    refine geom.2.2.2.2.trans ?_
    push_cast
    congr 1
    ring
  have err := (abs_le.mp (AdaptiveD9IntegratedReciprocal.reciprocal_error
    (by dsimp [k]; omega : 760 ≤ k))).1
  have err' : -error q ≤ D b-D a := by
    apply (neg_le_neg ?_).trans err
    rw [show k/32=q/2 by dsimp [k]; omega]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have h : (k:ℝ) ≤ (16*q+15:ℕ) := by exact_mod_cast (show k ≤ 16*q+15 by dsimp [k]; omega)
    push_cast at h
    linarith only [h]
  unfold D at err'
  have sum_eq : fine q j = Cutpoints.cumulative ⌊b⌋₊ - Cutpoints.cumulative ⌊a⌋₊ := by
    change (∑ p ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (p:ℝ)⁻¹) = _
    simpa only [one_div] using PrimeMass.bin_eq (Nat.floor_mono grow)
  have logLower := (log_bounds (show 0 ≤ 1/(k:ℝ) by positivity)).1
  rw [show (1/(k:ℝ))^2/2 = 1/(2*(k:ℝ)^2) by ring] at logLower
  have invLower : 1/(16*(q:ℝ))-(j:ℝ)/(16*(q:ℝ))^2 ≤ 1/(k:ℝ) := by
    have h := linear_reciprocal (b:=16*(q:ℝ)) (u:=(j:ℝ)) (by positivity) (small j)
    simpa [k] using h
  have square : 1/(2*(k:ℝ)^2) ≤ 1/(2*(16*(q:ℝ))^2) := by
    have h : 16*(q:ℝ) ≤ (k:ℝ) := by dsimp [k]; push_cast; linarith only [small j]
    exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h _) (by norm_num))
  linarith only [sum_eq, err', rat, logLower, invLower, square, error_le_word q,
    show ((j:ℝ)+1/2)/(16*(q:ℝ))^2 =
      (j:ℝ)/(16*(q:ℝ))^2+1/(2*(16*(q:ℝ))^2) by ring]

private theorem fine_upper {q j : ℕ} (lo : 48 ≤ q) (hj : j < 16) :
    fine q j ≤ 1/(16*(q:ℝ)) + (errorWord q:ℝ)/scale := by
  let k := 16*q+j
  have kp : 0 < (k:ℝ) := Nat.cast_pos.mpr (by dsimp [k]; omega)
  have qpos : 0 < (q:ℝ) := Nat.cast_pos.mpr (by omega)
  let a := boundary k
  let b := boundary (k+1)
  have grow : a ≤ b := FineD9.boundary_mono (Nat.le_succ k)
  have geom := FinePrimeMass.block_geometry (show k < k+1 by omega) (by omega)
    (show 26 ≤ 69*k/1600 by dsimp [k]; omega)
  have rat : log (log b)-log (log a) = log (1+1/(k:ℝ)) := by
    refine geom.2.2.2.2.trans ?_
    push_cast
    congr 1
    ring
  have err := (abs_le.mp (AdaptiveD9IntegratedReciprocal.reciprocal_error
    (by dsimp [k]; omega : 760 ≤ k))).2
  have err' : D b-D a ≤ error q := by
    apply err.trans
    rw [show k/32=q/2 by dsimp [k]; omega]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have h : (k:ℝ) ≤ (16*q+15:ℕ) := by exact_mod_cast (show k ≤ 16*q+15 by dsimp [k]; omega)
    push_cast at h
    linarith only [h]
  unfold D at err'
  have sum_eq : fine q j = Cutpoints.cumulative ⌊b⌋₊ - Cutpoints.cumulative ⌊a⌋₊ := by
    change (∑ p ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (p:ℝ)⁻¹) = _
    simpa only [one_div] using PrimeMass.bin_eq (Nat.floor_mono grow)
  have logUpper := Real.log_le_sub_one_of_pos (show 0 < 1+1/(k:ℝ) by positivity)
  have invUpper : 1/(k:ℝ) ≤ 1/(16*(q:ℝ)) := by
    apply one_div_le_one_div_of_le (by positivity)
    dsimp [k]
    push_cast
    linarith only [Nat.cast_nonneg (α:=ℝ) j]
  linarith only [sum_eq, err', rat, logUpper, invUpper, error_le_word q]

/-- A nonnegative lower mass for any prefix of one dyadic prime bit. -/
def rightPrefix (q d : ℕ) : ℝ :=
  max 0 ((d:ℝ)/(16*(q:ℝ))-(d:ℝ)^2/(2*(16*(q:ℝ))^2)-d*(errorWord q:ℝ)/scale)

theorem rightPrefix_sound {q d : ℕ} (lo : 48 ≤ q) (hi : d ≤ 16) :
    0 ≤ rightPrefix q d ∧ rightPrefix q d ≤
      ∑ p ∈ FinePrimeMass.block (16*q) (16*q+d), (p:ℝ)⁻¹ := by
  let f (j : ℕ) := 1/(16*(q:ℝ))-((j:ℝ)+1/2)/(16*(q:ℝ))^2-(errorWord q:ℝ)/scale
  have identity : ∀ k : ℕ, (∑ j ∈ range k, f j) =
      (k:ℝ)/(16*(q:ℝ))-(k:ℝ)^2/(2*(16*(q:ℝ))^2)-k*(errorWord q:ℝ)/scale := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ,ih]; push_cast; unfold f; ring
  have m : (∑ j ∈ range d, f j) ≤ ∑ j ∈ range d, fine q j :=
    sum_le_sum fun j hj => fine_lower lo ((mem_range.mp hj).trans_le hi)
  have read : (∑ j ∈ range d, fine q j) =
      ∑ p ∈ FinePrimeMass.block (16*q) (16*q+d), (p:ℝ)⁻¹ := by
    rw [FineD9.sum_over_bins (16*q) (16*q+d) (Nat.le_add_right ..)]
    rw [Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel_left, fine, FineD9.bin]
  rw [identity,read] at m
  exact ⟨le_max_left .., max_le (sum_nonneg (fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))) m⟩

def fullWord (q : ℕ) : ℕ := scale*(2*q-1)/(2*q*q)-16*errorWord q

def prefixWord (q : ℕ) : ℕ := scale*(480*q-155)/(64*q*q)-120*errorWord q

def upperWord (q : ℕ) : ℕ := Elementary.up scale q+16*errorWord q

theorem upperWord_sound {q : ℕ} (lo : 48 ≤ q) :
    1/(q:ℝ) ≤ (upperWord q:ℝ)/scale ∧
    (∑ p ∈ FinePrimeMass.block (16*q) (16*q+16), (p:ℝ)⁻¹) ≤ (upperWord q:ℝ)/scale := by
  have qpos : 0 < q := by omega
  have sp : 0 < (scale:ℝ) := by norm_num [scale]
  have ceil := (round_div scale q qpos).2
  have first : 1/(q:ℝ) ≤ (Elementary.up scale q:ℝ)/scale := by
    apply (le_div_iff₀ sp).mpr
    convert ceil using 1
    ring
  have bound := sum_le_sum (s:=range 16) fun j hj => fine_upper lo (mem_range.mp hj)
  rw [FineD9.sum_over_bins (16*q) (16*q+16) (Nat.le_add_right ..),Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel_left]
  have moved : (∑ j ∈ range 16, fine q j) =
      ∑ j ∈ range 16, ∑ p ∈ FineD9.bin (16*q+j), (p:ℝ)⁻¹ := by rfl
  rw [←moved]
  have standard : (∑ _ ∈ range 16, (1/(16*(q:ℝ)) + (errorWord q:ℝ)/scale)) =
      1/(q:ℝ)+16*(errorWord q:ℝ)/scale := by
    simp [nsmul_eq_mul]
    ring
  rw [standard] at bound
  unfold upperWord
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,add_div]
  exact ⟨by linarith only [first, (show 0 ≤ 16*(errorWord q:ℝ)/scale by positivity)],
    by linarith only [bound,first]⟩

private theorem floor_difference {m d e : ℕ} (dp : 0 < d) :
    (((m/d-e:ℕ):ℝ)/scale) ≤ max 0 ((m:ℝ)/d/scale-e/scale) := by
  by_cases ge : e ≤ m/d
  · rw [Nat.cast_sub ge]
    have low := (round_div m d dp).1
    have sp : 0 < (scale:ℝ) := by norm_num [scale]
    refine le_max_of_le_right ?_
    rw [sub_div]
    exact sub_le_sub_right (div_le_div_of_nonneg_right low sp.le) _
  · rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero,zero_div]
    exact le_max_left ..

theorem fullWord_sound {q : ℕ} (lo : 48 ≤ q) : (fullWord q:ℝ)/scale ≤ rightPrefix q 16 := by
  unfold fullWord rightPrefix
  have qpos : 0 < q := by omega
  have den : 0 < 2*q*q := by positivity
  refine (floor_difference den).trans_eq ?_
  push_cast [Nat.cast_sub (show 1 ≤ 2*q by omega)]
  congr 1
  have q0 : (q:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have sc : (scale:ℝ) ≠ 0 := by norm_num [scale]
  field_simp [q0,sc]

theorem prefixWord_sound {q : ℕ} (lo : 48 ≤ q) :
    (prefixWord q:ℝ)/scale ≤ ∑ d ∈ Ico 1 16, rightPrefix q d := by
  unfold prefixWord
  have qpos : 0 < q := by omega
  have den : 0 < 64*q*q := by positivity
  apply (floor_difference den).trans
  apply max_le (sum_nonneg (fun _ _ => le_max_left ..))
  have pointwise := sum_le_sum (s:=Ico (1:ℕ) 16) (fun d _ =>
    le_max_right 0 ((d:ℝ)/(16*(q:ℝ))-(d:ℝ)^2/(2*(16*(q:ℝ))^2)-d*(errorWord q:ℝ)/scale))
  refine (le_of_eq ?_).trans pointwise
  push_cast [Nat.cast_sub (show 155 ≤ 480*q by omega)]
  rw [Finset.sum_Ico_eq_sum_range]
  norm_num [Finset.sum_range_succ]
  have q0 : (q:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have sc : (scale:ℝ) ≠ 0 := by norm_num [scale]
  field_simp [q0,sc]
  ring

/-- The two moment estimates of the full bit and the fifteen proper
prefixes, with the same error word. -/
theorem right_moments {q : ℕ} (lo : 48 ≤ q) :
    (1/(q:ℝ)-1/(2*(q:ℝ)^2)-16*(errorWord q:ℝ)/scale ≤
      ∑ j ∈ range 16, fine q j) ∧
    (15/(2*(q:ℝ))-155/(64*(q:ℝ)^2)-120*(errorWord q:ℝ)/scale ≤
      ∑ d ∈ range 15, ∑ j ∈ range (d+1), fine q j) := by
  let f := fun j : ℕ => 1/(16*(q:ℝ)) - ((j:ℝ)+1/2)/(16*(q:ℝ))^2 - (errorWord q:ℝ)/scale
  have full : (∑ j∈range 16, f j) ≤ ∑ j∈range 16, fine q j :=
    sum_le_sum fun j hj => fine_lower lo (mem_range.mp hj)
  have prefixes : (∑ d∈range 15, ∑ j∈range (d+1), f j) ≤
      ∑ d∈range 15, ∑ j∈range (d+1), fine q j := by
    apply sum_le_sum
    intro d hd
    exact sum_le_sum fun j hj => fine_lower lo (by have := mem_range.mp hd; have := mem_range.mp hj; omega)
  constructor
  · refine le_trans (le_of_eq ?_) full
    simp only [f, Finset.sum_range_succ]
    ring
  · refine le_trans (le_of_eq ?_) prefixes
    simp only [f, Finset.sum_range_succ]
    ring

#print axioms right_moments
#print axioms rightPrefix_sound
#print axioms fullWord_sound
#print axioms prefixWord_sound
#print axioms upperWord_sound

end
end OppermannP2.D8RightMoments
