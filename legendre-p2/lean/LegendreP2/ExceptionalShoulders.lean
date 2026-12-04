module

public import LegendreP2.ExceptionalMean
public import Mathlib.NumberTheory.Chebyshev

@[expose] public section

namespace LegendreP2.ExceptionalMean
open Real MeasureTheory Set
noncomputable section

def defect (δ t : ℝ) := δ*t-(Chebyshev.psi ((1+δ)*t)-Chebyshev.psi t)
def energy (δ t : ℝ) := defect δ t ^ 2

private theorem energy_integrable {δ a b : ℝ} (hδ : 0≤δ) (ha : 0≤a) (hab : a≤b) :
    IntervalIntegrable (energy δ) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  let M := δ*b+Chebyshev.psi ((1+δ)*b)+Chebyshev.psi b
  have sm := Chebyshev.psi_mono.measurable
  refine Measure.integrableOn_of_bounded (M:=M^2) (by simp) ?_ ?_
  · unfold energy defect
    exact (((measurable_const.mul measurable_id).sub
      ((sm.comp (measurable_const.mul measurable_id)).sub sm)).pow_const 2).aestronglyMeasurable
  · apply (ae_restrict_iff' measurableSet_Ioc).mpr
    filter_upwards with t ht
    have c : 0≤1+δ := by linarith
    have h₁ := Chebyshev.psi_mono (mul_le_mul_of_nonneg_left ht.2 c)
    have h₂ := Chebyshev.psi_mono ht.2
    have ht' := ha.trans ht.1.le
    have m := mul_le_mul_of_nonneg_left ht.2 hδ
    have bnd : |defect δ t|≤M := by
      apply abs_le.mpr
      dsimp [defect,M]
      constructor <;> linarith [Chebyshev.psi_nonneg ((1+δ)*t),Chebyshev.psi_nonneg t,
        mul_nonneg hδ ht',Chebyshev.psi_nonneg ((1+δ)*b),Chebyshev.psi_nonneg b]
    change ‖defect δ t^2‖≤_
    simpa [Real.norm_eq_abs,abs_pow] using pow_le_pow_left₀ (abs_nonneg _) bnd 2

private theorem square_triangle (A C : ℝ) (hc : 0<C) :
    (∫ s in 0..(A/C),(A-C*s)^2) = A^3/(3*C) := by
  have deriv (s : ℝ) (_ : s∈uIcc 0 (A/C)) :
      HasDerivAt (fun t => -(A-C*t)^3/(3*C)) ((A-C*s)^2) s := by
    apply (((((hasDerivAt_const s A).sub ((hasDerivAt_id s).const_mul C)).pow 3).neg).div_const _).congr_deriv
    simp only [id_eq,mul_one,Pi.sub_apply]
    field_simp; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt deriv (by apply Continuous.intervalIntegrable; fun_prop)]
  field_simp; ring

/-- The area under the two squared linear deficits, for the true Chebyshev
ψ increment and the affine changes of variable at both square endpoints. -/
theorem shoulder_energy {δ A C P Q : ℝ} (hd : 0≤δ) (ha : 0≤A) (hc : 0<C)
    (leftEnd : 0≤P-A/C) (rightEnd : 0≤Q)
    (leftBound : ∀ s∈Icc 0 (A/C), A-C*s ≤ defect δ (P-s))
    (rightBound : ∀ s∈Icc 0 (A/C), A-C*s ≤ defect δ ((Q+s)/(1+δ))) :
    A^3/(3*C)*(1+1/(1+δ)) ≤
      (∫ t in (P-A/C)..P, energy δ t) +
      ∫ t in (Q/(1+δ))..((Q+A/C)/(1+δ)), energy δ t := by
  let w := A/C
  have wp : 0≤w := div_nonneg ha hc.le
  have dp : 0<1+δ := by linarith
  have L : IntervalIntegrable (fun s => energy δ (P-s)) volume 0 w := by
    have hl : IntervalIntegrable (energy δ) volume (P-w) P := energy_integrable hd leftEnd (by linarith)
    simpa only [sub_self,sub_sub_cancel] using hl.symm.comp_sub_left P
  have R : IntervalIntegrable (fun s => energy δ ((Q+s)/(1+δ))) volume 0 w := by
    have m : IntervalIntegrable (energy δ) volume ((Q+0)/(1+δ)) ((Q+w)/(1+δ)) :=
      energy_integrable hd (by positivity) (div_le_div_of_nonneg_right (by linarith) dp.le)
    have scale : IntervalIntegrable (fun u => energy δ (u/(1+δ))) volume Q (Q+w) := by
      simpa [div_eq_mul_inv,mul_comm,dp.ne'] using m.comp_mul_right (c:=(1+δ)⁻¹)
    simpa only [sub_self,add_sub_cancel_left] using scale.comp_add_left Q
  have tri : IntervalIntegrable (fun s => (A-C*s)^2) volume 0 w := by
    apply Continuous.intervalIntegrable; fun_prop
  have pos (s : ℝ) (hs : s∈Icc 0 w) : 0≤A-C*s := by
    have := (le_div_iff₀ hc).mp hs.2
    linarith
  have h₁ := intervalIntegral.integral_mono_on wp tri L (fun s hs => pow_le_pow_left₀ (pos s hs) (leftBound s hs) 2)
  have h₂ := intervalIntegral.integral_mono_on wp tri R (fun s hs => pow_le_pow_left₀ (pos s hs) (rightBound s hs) 2)
  have eqw : (∫ s in 0..w,(A-C*s)^2)=A^3/(3*C) := square_triangle A C hc
  rw [eqw,intervalIntegral.integral_comp_sub_left,sub_zero] at h₁
  rw [eqw,show (fun s => energy δ ((Q+s)/(1+δ))) =
    (fun s => (fun u => energy δ (u/(1+δ))) (Q+s)) from rfl,
    intervalIntegral.integral_comp_add_left (fun u => energy δ (u/(1+δ))) Q,add_zero,intervalIntegral.integral_comp_div _ dp.ne'] at h₂
  simp only [smul_eq_mul] at h₂
  have hdiv := (div_le_iff₀ dp).mpr (by linarith only [h₂] :
    A^3/(3*C) ≤ (∫ t in (Q/(1+δ))..((Q+w)/(1+δ)),energy δ t)*(1+δ))
  dsimp only [w] at *
  rw [mul_add,mul_one,mul_one_div]
  exact add_le_add h₁ hdiv

/-- A local lower bound including the central interval and both shoulders.
All three hypotheses concern actual prime-power increments on the stated
subintervals. -/
theorem whole_energy {δ A C P Q h v : ℝ} (hd : 0≤δ) (ha : 0≤A) (hc : 0<C)
    (he : 0≤P-A/C) (hpq : P≤Q/(1+δ)) (hv : 0≤v*h)
    (core : ∀ t∈Set.Ioo P (Q/(1+δ)), v*h ≤ defect δ t)
    (leftBound : ∀ s∈Icc 0 (A/C), A-C*s ≤ defect δ (P-s))
    (rightBound : ∀ s∈Icc 0 (A/C), A-C*s ≤ defect δ ((Q+s)/(1+δ))) :
    (Q/(1+δ)-P)*(v*h)^2 + A^3/(3*C)*(1+1/(1+δ)) ≤
      ∫ t in (P-A/C)..((Q+A/C)/(1+δ)), energy δ t := by
  have w := div_nonneg ha hc.le
  have dp : 0<1+δ := by linarith
  have hp : 0≤P := by linarith
  have qr := hp.trans hpq
  have qpos : 0≤Q := by simpa using (le_div_iff₀ dp).mp qr
  have wings := shoulder_energy hd ha hc he qpos leftBound rightBound
  have ci := energy_integrable hd hp hpq
  have central := intervalIntegral.integral_mono_on_of_le_Ioo hpq (intervalIntegrable_const) ci
    (fun t ht => pow_le_pow_left₀ hv (core t ht) 2)
  rw [intervalIntegral.integral_const,smul_eq_mul] at central
  have li := energy_integrable hd he (by linarith : P-A/C ≤ P)
  have ri := energy_integrable hd qr (div_le_div_of_nonneg_right (show Q≤Q+A/C by linarith) dp.le)
  rw [←intervalIntegral.integral_add_adjacent_intervals (li.trans ci) ri,
    ←intervalIntegral.integral_add_adjacent_intervals li ci]
  linarith only [central,wings]

/-- Assigning each integration point to the square interval containing its
midpoint prevents duplicate contributions, even for consecutive exceptions. -/
theorem disjoint_energy (S : Finset ℕ) (l r : ℕ→ℝ) {δ B Y c : ℝ} (hd : 0≤δ) (hb : 0≤B)
    (hby : B≤Y) (inside : ∀ n∈S, B≤l n ∧ l n≤r n ∧ r n≤Y)
    (midpoint : ∀ n∈S, ∀ t∈Ioc (l n) (r n), (n:ℝ)^2<c*t ∧ c*t≤((n:ℝ)+1)^2) :
    (∑ n∈S, ∫ t in l n..r n, energy δ t) ≤ ∫ t in B..Y, energy δ t := by
  let sets : ℕ→Set ℝ := fun n => Ioc (l n) (r n)
  have incl (n : ℕ) (hn : n∈S) : sets n⊆Ioc B Y := Ioc_subset_Ioc (inside n hn).1 (inside n hn).2.2
  have ig := (energy_integrable hd hb hby).1
  have dis : Set.Pairwise (↑S) (fun i j => Disjoint (sets i) (sets j)) := by
    intro i hi j hj ne
    apply Set.disjoint_left.mpr
    intro t ht ht'
    have iB := midpoint i hi t ht
    have jB := midpoint j hj t ht'
    rcases Nat.lt_or_gt_of_ne ne with ij | ji
    · have p : (i:ℝ) + 1 ≤ (j:ℝ) := by exact_mod_cast ij
      exact jB.1.not_ge (iB.2.trans (pow_le_pow_left₀ (by positivity) p 2))
    · have p : (j:ℝ) + 1 ≤ (i:ℝ) := by exact_mod_cast ji
      exact iB.1.not_ge (jB.2.trans (pow_le_pow_left₀ (by positivity) p 2))
  have union := integral_biUnion_finset S (s:=sets) (fun _ _ => measurableSet_Ioc) dis
    (fun n hn => ig.mono_set (incl n hn))
  have sub : (⋃ n∈S, sets n) ⊆ Ioc B Y := iUnion₂_subset incl
  have cmp := setIntegral_mono_set (s := ⋃ n ∈ S, sets n) ig (Filter.Eventually.of_forall (fun t => sq_nonneg (defect δ t))) sub.eventuallyLE
  rw [union] at cmp
  rw [intervalIntegral.integral_of_le hby]
  refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) cmp
  intro n hn; exact intervalIntegral.integral_of_le (inside n hn).2.1

end
end LegendreP2.ExceptionalMean
