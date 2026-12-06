import OppermannP2.Analytic.HeadTail.HeadTailJensenAudit
import OppermannP2.Analytic.HeadTail.HeadTailPairDensityAudit

/-! Uniform geometric moments for short boxes with two concentrated
prime factors at the upper end. -/
namespace OppermannP2.HeadTailWindowMoment

open Finset Real
open PrefixCrossedMomentsAudit (dyad G)
open HeadTailPairDensity (geometric_square_moment)
open HeadTailDiagonal (geometric_mean_le)
open private dyad_pos dyad_order pow_dyad G_pos from OppermannP2.Analytic.HeadTail.PrefixCrossedMomentsAudit
open private geometric_from_top from OppermannP2.Analytic.HeadTail.HeadTailDiagonalAudit

noncomputable section

def second (q : ℝ) : ℝ := q*(1+q)/(1-q)^3

def first (q : ℝ) : ℝ := q/(1-q)^2

def zeroth (q : ℝ) : ℝ := (1-q)⁻¹

theorem geometric_zero_le (N : ℕ) {q : ℝ} (q0 : 0 ≤ q) (q1 : q < 1) :
    (∑ j∈range N,q^j) ≤ zeroth q := by
  rw [zeroth,←one_div]
  apply (le_div_iff₀ (sub_pos.mpr q1)).mpr
  rw [geom_sum_mul_neg]
  linarith only [pow_nonneg q0 N]

theorem geometric_first_le (N : ℕ) {q : ℝ} (q0 : 0 ≤ q) (q1 : q < 1) :
    (∑ j∈range N,q^j*(j:ℝ)) ≤ first q := by
  simp_rw [mul_comm (q^_)]
  have fac : 0 ≤ q/(1-q) := div_nonneg q0 (sub_pos.mpr q1).le
  refine (geometric_mean_le q N q0 q1).trans ((mul_le_mul_of_nonneg_right
    (geometric_zero_le N q0 q1) fac).trans_eq ?_)
  unfold zeroth first
  field_simp [(sub_pos.mpr q1).ne']

theorem geometric_second_le (N : ℕ) {q : ℝ} (q0 : 0 ≤ q) (q1 : q < 1) :
    (∑ j∈range N,q^j*(j:ℝ)^2) ≤ second q := by
  cases N with
  | zero =>
    simp only [range_zero,sum_empty]
    unfold second
    positivity [sub_pos.mpr q1]
  | succ n =>
    rw [sum_range_succ']
    simp only [Nat.cast_zero,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,add_zero]
    have he (j : ℕ) : q^(j+1)*((j+1:ℕ):ℝ)^2 = q*(q^j*((j:ℝ)+1)^2) := by
      rw [Nat.cast_add,Nat.cast_one,pow_succ]
      ring
    simp only [he,←mul_sum]
    exact (mul_le_mul_of_nonneg_left (geometric_square_moment q0 q1 n) q0).trans_eq
      (by unfold second; ring)

def squareMoment (q lin eps : ℝ) : ℝ :=
  lin^2*second q+2*lin*(lin+eps)*first q+(lin+eps)^2*zeroth q

theorem square_moment_le (N : ℕ) {q lin eps : ℝ}
    (q0 : 0 ≤ q) (q1 : q < 1) (lin0 : 0 ≤ lin) (eps0 : 0 ≤ eps) :
    (∑ j∈range N,q^j*(lin*((j:ℝ)+1)+eps)^2) ≤ squareMoment q lin eps := by
  have point (j : ℕ) : q^j*(lin*((j:ℝ)+1)+eps)^2 =
      lin^2*(q^j*(j:ℝ)^2)+2*lin*(lin+eps)*(q^j*(j:ℝ))+(lin+eps)^2*q^j := by ring
  simp only [point,sum_add_distrib,←mul_sum,squareMoment]
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (geometric_second_le N q0 q1) (sq_nonneg _))
    (mul_le_mul_of_nonneg_left (geometric_first_le N q0 q1) (by positivity)))
    (mul_le_mul_of_nonneg_left (geometric_zero_le N q0 q1) (sq_nonneg _))

/-- The density near the top uses a quadratic bound in the short
deficit. Below the top window, the geometric tail needs only unit density. -/
theorem window_split (S : Finset ℕ) {rho : ℕ → ℝ} {t B W gamma lin eps : ℝ}
    (tp : 0 < t) (gamma0 : 0 ≤ gamma) (lin0 : 0 ≤ lin) (eps0 : 0 ≤ eps)
    (cap : ∀ j∈S, (j:ℝ) ≤ B) (unit : ∀ j∈S, rho j ≤ 1)
    (near : ∀ j∈S, B-(j:ℝ) ≤ W → rho j ≤ gamma*(lin*(B-j)+eps)^2) :
    (∑ j∈S, rho j * dyad (-t*(B-j))) ≤
      gamma*squareMoment (dyad (-t)) lin eps+dyad (-t*W)*G t := by
  classical
  let Top := S.filter (fun j : ℕ => B-(j:ℝ) ≤ W)
  let Tail := S.filter (fun j : ℕ => ¬ B-(j:ℝ) ≤ W)
  let K := ⌊B⌋₊
  let q := dyad (-t)
  have q0 : 0 ≤ q := (dyad_pos _).le
  have q1 : q < 1 := by
    unfold q dyad
    simpa using (rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ) < 2)
      (show -t < 0 by linarith only [tp]))
  have tail : (∑ j∈Tail,rho j*dyad (-t*(B-j))) ≤ dyad (-t*W)*G t := by
    calc
      _ ≤ ∑ j∈Tail,dyad (t*j+(-t*B)) := by
        apply sum_le_sum
        intro j hj
        rw [show t*(j:ℝ)+(-t*B) = -t*(B-j) by ring]
        exact (mul_le_mul_of_nonneg_right (unit j (mem_filter.mp hj).1) (dyad_pos _).le).trans_eq
          (one_mul _)
      _ ≤ _ := by
        rw [mul_comm (dyad (-t*W)) (G t)]
        apply geometric_from_top Tail tp
        intro j hj
        have h := lt_of_not_ge (mem_filter.mp hj).2
        nlinarith only [mul_nonneg tp.le (sub_nonneg.mpr h.le)]
  have Kcap (j : ℕ) (hj : j∈Top) : j ≤ K := Nat.le_floor (cap j (mem_filter.mp hj).1)
  have subExact (j : ℕ) (hj : j∈Top) : ((K-j:ℕ):ℝ)=(K:ℝ)-j :=
    Nat.cast_sub (Kcap j hj)
  have top_point (j : ℕ) (hj : j∈Top) :
      rho j*dyad (-t*(B-j)) ≤ gamma*(q^(K-j)*(lin*(((K-j:ℕ):ℝ)+1)+eps)^2) := by
    obtain ⟨hjs,hW⟩ := mem_filter.mp hj
    have jd := cap j hjs
    have B0 : 0 ≤ B := (Nat.cast_nonneg j).trans jd
    have Kb : (K:ℝ) ≤ B := Nat.floor_le B0
    have bk : B ≤ (K:ℝ)+1 := (Nat.lt_floor_add_one B).le
    have sq0 : 0 ≤ lin*(B-(j:ℝ))+eps :=
      add_nonneg (mul_nonneg lin0 (sub_nonneg.mpr jd)) eps0
    have linle : lin*(B-(j:ℝ))+eps ≤ lin*(((K-j:ℕ):ℝ)+1)+eps := by
      rw [subExact j hj]
      linarith only [mul_le_mul_of_nonneg_left bk lin0]
    have exp_le : dyad (-t*(B-j)) ≤ q^(K-j) := by
      unfold q
      rw [pow_dyad,subExact j hj]
      apply dyad_order
      nlinarith only [mul_nonneg tp.le (sub_nonneg.mpr Kb)]
    calc
      _ ≤ (gamma*(lin*(B-j)+eps)^2)*dyad (-t*(B-j)) :=
        mul_le_mul_of_nonneg_right (near j hjs hW) (dyad_pos _).le
      _ ≤ (gamma*(lin*(((K-j:ℕ):ℝ)+1)+eps)^2)*q^(K-j) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ sq0 linle 2) gamma0)
          exp_le (dyad_pos _).le (mul_nonneg gamma0 (sq_nonneg _))
      _ = _ := by ring
  let f (j : ℕ) := q^j*(lin*((j:ℝ)+1)+eps)^2
  have inj : ∀ a∈Top,∀ b∈Top,K-a=K-b → a=b :=
    fun a ha b hb e => by have h₁ := Kcap a ha; have h₂ := Kcap b hb; omega
  have subset : Top.image (K-·) ⊆ range (K+1) := by
    intro j hj
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le _ _))
  have top : (∑ j∈Top,rho j*dyad (-t*(B-j))) ≤ gamma*squareMoment q lin eps := by
    calc
      _ ≤ ∑ j∈Top,gamma*f (K-j) := sum_le_sum top_point
      _ = gamma*(∑ j∈Top.image (K-·),f j) := by rw [mul_sum,sum_image inj]
      _ ≤ gamma*(∑ j∈range (K+1),f j) :=
        mul_le_mul_of_nonneg_left
          (sum_le_sum_of_subset_of_nonneg subset (fun j _ _ => by unfold f; positivity)) gamma0
      _ ≤ _ := mul_le_mul_of_nonneg_left (square_moment_le (K+1) q0 q1 lin0 eps0) gamma0
  rw [←sum_filter_add_sum_filter_not S (fun j : ℕ => B-(j:ℝ) ≤ W)]
  exact add_le_add top tail

end

end OppermannP2.HeadTailWindowMoment

#print axioms OppermannP2.HeadTailWindowMoment.window_split
