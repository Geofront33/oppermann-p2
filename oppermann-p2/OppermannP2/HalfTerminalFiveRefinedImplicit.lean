import OppermannP2.HalfTerminalQuadraticImplicit

/-! Tighter integer reciprocal-mass words for the existing width-four implicit
blocks. The cutpoints, prime sets and score bounds are unchanged. -/

namespace OppermannP2.HalfTerminalFive.RefinedImplicit

open Finset LegendreP2 FiniteSieve Cutpoints Elementary
open LegendreP2.ImplicitBlock (denom)
open HalfJoint.ImplicitGroups (MassEdgeBound denom_le_cut_two_of_mass)
open private score_nonneg excess_le from LegendreP2.Cutpoints
open private denom_pos floor_bound ceil_bound nat_sub_bound from LegendreP2.ImplicitBlock

private theorem nonneg_from_derivative {F derivative : ℝ → ℝ} (atZero : F 0 = 0)
    (diff : ∀ y, 0 ≤ y → HasDerivAt F (derivative y) y)
    (nonneg : ∀ y, 0 ≤ y → 0 ≤ derivative y)
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ F x := by
  have mono : MonotoneOn F (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · intro y hy
      exact (diff y hy).continuousAt.continuousWithinAt
    · intro y hy
      exact (diff y (interior_subset hy)).differentiableAt.differentiableWithinAt
    · intro y hy
      have hy' : 0 ≤ y := interior_subset hy
      rw [(diff y hy').deriv]
      exact nonneg y hy'
  simpa [atZero] using mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx

theorem log_bounds {x : ℝ} (hx : 0 ≤ x) :
    x - x^2/2 + x^3/3 - x^4/4 ≤ Real.log (1+x) ∧
      Real.log (1+x) ≤ x - x^2/2 + x^3/3 := by
  let error (y : ℝ) := y - y^2/2 + y^3/3 - Real.log (1+y)
  have derivative (y : ℝ) (hy : 0 ≤ y) : HasDerivAt error (y^3/(1+y)) y := by
    have idDeriv := hasDerivAt_id y
    have pos : (1:ℝ)+y ≠ 0 := by positivity
    apply (((idDeriv.sub ((idDeriv.pow 2).div_const 2)).add ((idDeriv.pow 3).div_const 3)).sub
      ((idDeriv.const_add 1).log pos)).congr_deriv
    simp only [id_eq]
    field_simp
    ring
  have cubic := nonneg_from_derivative (F:=error) (by simp [error]) derivative
    (fun y hy => div_nonneg (pow_nonneg hy _) (by positivity)) hx
  let lowerError (y : ℝ) := y^4/4 - error y
  have lowerDerivative (y : ℝ) (hy : 0 ≤ y) : HasDerivAt lowerError (y^4/(1+y)) y := by
    have pos : (1:ℝ)+y ≠ 0 := by positivity
    apply ((((hasDerivAt_id y).pow 4).div_const 4).sub (derivative y hy)).congr_deriv
    simp only [id_eq]
    field_simp
    ring
  have quartic := nonneg_from_derivative (F:=lowerError) (by simp [lowerError,error])
    lowerDerivative (fun y hy => div_nonneg (pow_nonneg hy _) (by positivity)) hx
  dsimp [error,lowerError] at cubic quartic
  constructor <;> linarith only [cubic,quartic]

private theorem real_mass_bounds {u X Y : ℝ} (hu : 3200 ≤ u)
    (hx : 0 < X) (hy : 0 < Y)
    (hX : X ≤ cut (2^25) (target u)) (hY : Y ≤ cut (2^25) (target (u+4))) :
    let δ := 4/u
    let S := ∑ p ∈ block u (u+4), (p:ℝ)⁻¹
    δ-δ^2/2+δ^3/3-δ^4/4 - (if u=3200 then 0 else X⁻¹) ≤ S ∧
      S ≤ δ-δ^2/2+δ^3/3+Y⁻¹ := by
  dsimp only
  have upos : 0 < u := by linarith
  have vpos : 0 < u+4 := by positivity
  have scoreOrder : u ≤ u+4 := by linarith
  have targetOrder : target u ≤ target (u+4) :=
    Real.log_le_log (div_pos upos (by norm_num))
      (div_le_div_of_nonneg_right scoreOrder (by norm_num))
  have diff : target (u+4)-target u = Real.log (1+4/u) := by
    simp only [target,Real.log_div upos.ne' (by norm_num : (3200:ℝ) ≠ 0),
      Real.log_div vpos.ne' (by norm_num : (3200:ℝ) ≠ 0)]
    rw [sub_sub_sub_cancel_right,←Real.log_div vpos.ne' upos.ne']
    congr 1
    field_simp
  have exactMass := actual_mass_between (2^25) targetOrder
  rw [diff] at exactMass
  simp only [one_div] at exactMass
  change (∑ p ∈ block u (u+4), (p:ℝ)⁻¹) = _ at exactMass
  have left := excess_le (score_nonneg hu)
  have right := excess_le (score_nonneg (hu.trans scoreOrder))
  have leftBound : excess (2^25) (target u) ≤ (if u=3200 then 0 else X⁻¹) := by
    split_ifs with start
    · rw [start]
      norm_num [target,excess,Cutpoints.mass]
    · exact left.2.trans (by simpa [one_div] using one_div_le_one_div_of_le hx hX)
  have rightBound : excess (2^25) (target (u+4)) ≤ Y⁻¹ :=
    right.2.trans (by simpa [one_div] using one_div_le_one_div_of_le hy hY)
  have poly := log_bounds (x:=4/u) (by positivity)
  constructor
  · linear_combination poly.1 + leftBound + right.1 - exactMass
  · linear_combination poly.2 + left.1 + rightBound + exactMass

def upperNumerator (u : ℕ) : ℕ := 48*u^2 - 96*u + 256

def lowerNumerator (u : ℕ) : ℕ := upperNumerator u*u - 768

def low (Q u : ℕ) : ℕ :=
  Q*lowerNumerator u/(12*u^4) - (if u=3200 then 0 else up Q (denom u))

def high (Q u : ℕ) : ℕ :=
  up (Q*upperNumerator u) (12*u^3) + up Q (denom (u+4))

private theorem cast_numerators {u : ℕ} (hu : 3200 ≤ u) :
    (upperNumerator u:ℝ) = 48*(u:ℝ)^2-96*u+256 ∧
      (lowerNumerator u:ℝ) = 48*(u:ℝ)^3-96*(u:ℝ)^2+256*u-768 := by
  have times : 96*u ≤ 48*u^2 := by
    have h := Nat.mul_le_mul_right (48*u) (show 2≤u by omega)
    nlinarith only [h]
  have enough : 768 ≤ upperNumerator u*u := by
    have s : 256 ≤ upperNumerator u := by unfold upperNumerator; omega
    exact (by decide : 768=256*3) ▸ Nat.mul_le_mul s (by omega)
  have first : (upperNumerator u:ℝ) = 48*(u:ℝ)^2-96*u+256 := by
    unfold upperNumerator
    push_cast [Nat.cast_sub times]
    rfl
  refine ⟨first,?_⟩
  unfold lowerNumerator
  push_cast [Nat.cast_sub enough]
  rw [first]
  ring

theorem reciprocal_mass_words (bound : MassEdgeBound) {Q u : ℕ}
    (start : u=3200 ∨ 3202≤u) :
    let mass := ∑ p ∈ Cutpoints.block u (↑(u+4:ℕ)), (p:ℝ)⁻¹
    (low Q u:ℝ) ≤ Q*mass ∧ Q*mass ≤ (high Q u:ℝ) := by
  simp only [Nat.cast_add,Nat.cast_ofNat]
  have hu : 3200 ≤ u := by omega
  have hup : 0 < (u:ℝ) := by exact_mod_cast (by omega : 0 < u)
  have locations := real_mass_bounds (u:=u) (X:=denom u) (Y:=denom (u+4))
    (by exact_mod_cast hu) (by exact_mod_cast denom_pos u) (by exact_mod_cast denom_pos (u+4))
    (by exact_mod_cast denom_le_cut_two_of_mass bound start)
    (by exact_mod_cast denom_le_cut_two_of_mass bound (Or.inr (by omega : 3202≤u+4)))
  let mass := ∑ p ∈ block (u:ℝ) ((u:ℝ)+4), (p:ℝ)⁻¹
  have nonneg : 0 ≤ (Q:ℝ)*mass :=
    mul_nonneg (Nat.cast_nonneg _) (sum_nonneg (fun p _ => inv_nonneg.mpr (Nat.cast_nonneg p)))
  obtain ⟨castUpper,castLower⟩ := cast_numerators hu
  have lowPoly : ((lowerNumerator u:ℝ)/(12*(u:ℝ)^4)) =
      4/(u:ℝ)-(4/(u:ℝ))^2/2+(4/(u:ℝ))^3/3-(4/(u:ℝ))^4/4 := by
    rw [castLower]
    field_simp
    ring
  have highPoly : ((upperNumerator u:ℝ)/(12*(u:ℝ)^3)) =
      4/(u:ℝ)-(4/(u:ℝ))^2/2+(4/(u:ℝ))^3/3 := by
    rw [castUpper]
    field_simp
    ring
  have lo := floor_bound (Q*lowerNumerator u) (12*u^4) (by positivity)
  have hi := ceil_bound (Q*upperNumerator u) (12*u^3) (by positivity)
  push_cast at lo hi
  rw [mul_div_assoc,lowPoly] at lo
  rw [mul_div_assoc,highPoly] at hi
  have left := ceil_bound Q (denom u) (denom_pos u)
  have right := ceil_bound Q (denom (u+4)) (denom_pos (u+4))
  have scaledLow := mul_le_mul_of_nonneg_left locations.1 (Nat.cast_nonneg Q : (0:ℝ) ≤ Q)
  have scaledHigh := mul_le_mul_of_nonneg_left locations.2 (Nat.cast_nonneg Q : (0:ℝ) ≤ Q)
  change _ ≤ (Q:ℝ)*mass at scaledLow
  change (Q:ℝ)*mass ≤ _ at scaledHigh
  rw [mul_sub] at scaledLow
  rw [mul_add,←div_eq_mul_inv] at scaledHigh
  change (low Q u:ℝ) ≤ (Q:ℝ)*mass ∧ (Q:ℝ)*mass ≤ (high Q u:ℝ)
  constructor
  · unfold low
    apply nat_sub_bound nonneg
    by_cases first : u=3200
    · have firstReal : (u:ℝ)=3200 := by exact_mod_cast first
      rw [ite_eq_left firstReal,mul_zero,sub_zero] at scaledLow
      rw [ite_eq_left first,Nat.cast_zero,sub_zero]
      exact lo.trans scaledLow
    · have later : (u:ℝ)≠3200 := by exact_mod_cast first
      simp only [ite_eq_right first,ite_eq_right later] at scaledLow ⊢
      rw [←div_eq_mul_inv] at scaledLow
      linear_combination lo + scaledLow + left
  · unfold high
    push_cast
    linear_combination hi + scaledHigh + right

open HalfTerminalQuadratic in
def intersectGroup (Q top u : ℕ) : Group :=
  let old := Implicit.group Q top u (u+4)
  let precise := enclose Q (denom u) (low Q u) (high Q u)
  ⟨old.score,old.size,fun j => max (old.low j) (precise j).1,
    fun j => min (old.high j) (precise j).2⟩

open HalfTerminalQuadratic in
theorem intersect_certifies (bound : MassEdgeBound) {Q top u : ℕ} (hq : 0<Q)
    (start : u=3200 ∨ 3202≤u) :
    Greaves.GroupCertificate Q top (Cutpoints.block u (↑(u+4:ℕ))) (intersectGroup Q top u) 1 := by
  obtain ⟨scorePos,full,primes,scored,original⟩ := Implicit.certified bound (top:=top) hq start
    (show u+2≤u+4 by omega)
  have mass := reciprocal_mass_words (Q:=Q) bound start
  refine ⟨scorePos,full,primes,scored,?_⟩
  intro j live
  have old := original j live
  have precise := reciprocal_enclose (Cutpoints.block u (↑(u+4:ℕ))) hq (denom_pos u)
    (fun p hp => (denom_le_cut_two_of_mass bound start).trans
      (mem_Ioc.mp (mem_filter.mp hp).1).1.le) mass.1 mass.2 j
  simp only [intersectGroup,Nat.cast_max,Nat.cast_min,one_pow,one_mul] at old ⊢
  exact ⟨max_le old.1 precise.1,le_min old.2 precise.2⟩

#print axioms log_bounds
#print axioms reciprocal_mass_words
#print axioms intersect_certifies

end OppermannP2.HalfTerminalFive.RefinedImplicit

