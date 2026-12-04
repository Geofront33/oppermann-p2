import LegendreP2.DyadicFrequencyMoments
import OppermannP2.Analytic.ReciprocalPhase

namespace OppermannP2

open Finset Real LegendreP2.TentFourier

noncomputable section

-- These two Fourier-moment lemmas are adapted from the frozen Legendre
-- project's DyadicFourthMoments.lean, independently of its sieve tables.
theorem quarter_moments {t : ℝ} (ht : 0 < t) :
    moment t (1 / 4) ≤ 2.66 ∧ moment t (-1 / 4) ≤ 3.05 := by
  let c:=(2:ℝ)/π
  have cp : 0<c := by dsimp [c];positivity
  have cap : c≤2/3.1415 := by dsimp [c];gcongr;exact Real.pi_gt_d4.le
  have h1 : √c≤0.79791 := by nlinarith [Real.sq_sqrt cp.le,Real.sqrt_nonneg c]
  have h2 : √(√c)≤0.89327 := by nlinarith [Real.sq_sqrt (Real.sqrt_nonneg c),Real.sqrt_nonneg (√c)]
  have q : c^(1/4:ℝ)=√(√c) := by rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,←Real.rpow_mul cp.le];norm_num
  have p:=(moment_bound (e:=1/4) ht (by norm_num) (by norm_num)).2
  have m:=(moment_bound (e:=-1/4) ht (by norm_num) (by norm_num)).2
  change _≤2*c^((1/4:ℝ)+1)*_ at p
  change _≤2*c^((-1/4:ℝ)+1)*_ at m
  rw [Real.rpow_add_one cp.ne',q] at p
  rw [show (-1/4:ℝ)+1=1/4+1/2 by norm_num,Real.rpow_add cp,q,←Real.sqrt_eq_rpow] at m
  norm_num at p m
  constructor
  · linarith only [p,mul_le_mul h2 cap cp.le (by norm_num)]
  · linarith only [m,mul_le_mul h2 h1 (Real.sqrt_nonneg c) (by norm_num)]

def linearShape (A B C s : ℝ) := A+B*s^(1/4:ℝ)+C*s^(-1/4:ℝ)

theorem quarter_budget {A B C t : ℝ} (ht : 0<t) (a : 0≤A) (b : 0≤B) (c : 0≤C)
    (I : Finset ℕ) :
    (∑ k ∈ I, omega t (k + 1 : ℕ) * linearShape A B C (((k + 1 : ℕ) : ℝ) / t)) ≤
      2.55 * A + 2.66 * B + 3.05 * C := by
  let w:=fun k : ℕ=>omega t (k+1:ℕ)
  let s:=fun k : ℕ=>((k+1:ℕ):ℝ)/t
  have partialSum (e : ℝ) (lo : -1 < e) (hi : e < 1) : (∑ k ∈ I, w k * (s k) ^ e) ≤ moment t e :=
    (moment_bound ht lo hi).1.sum_le_tsum I (fun k _ => by simp only [w, s, omega]; positivity)
  have z : (∑k∈I,w k)≤2.55 := by simpa using (partialSum 0 (by norm_num) (by norm_num)).trans (half_moments ht).1
  have p:=(partialSum (1/4) (by norm_num) (by norm_num)).trans (quarter_moments ht).1
  have m:=(partialSum (-1/4) (by norm_num) (by norm_num)).trans (quarter_moments ht).2
  change (∑k∈I,w k*linearShape A B C (s k))≤_
  simp_rw [show ∀k,w k*linearShape A B C (s k)=w k*A+(w k*(s k)^(1/4:ℝ))*B+(w k*(s k)^(-1/4:ℝ))*C by intro k;unfold linearShape;ring]
  rw [sum_add_distrib,sum_add_distrib,←sum_mul,←sum_mul,←sum_mul]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right z a) (mul_le_mul_of_nonneg_right p b)) (mul_le_mul_of_nonneg_right m c)

/-- Summing the three separated D6 frequency terms for either half tent
gives the constants used in the relocated dyadic certificates. -/
theorem halfRadius_frequency_budget {n A : ℕ} (hn : 1999 ≤ n)
    (hA : A = n ^ 2 ∨ A = n * (n + 1)) {aspect a b c : ℝ}
    (hp : 0 < aspect) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (I : Finset ℕ)
    (x : ℕ → ℝ) (hlo : ∀ k ∈ I, (A : ℝ) ≤ x k)
    (hhi : ∀ k ∈ I, x k ≤ (A : ℝ) + 2 * (halfRadius n : ℝ)) :
    let S := Real.sqrt ((n : ℝ) ^ 2 + 2 * n)
    let F := fun k : ℕ => (((k + 1 : ℕ) : ℝ) / aspect) * (x k / (halfRadius n : ℝ))
    (∑ k ∈ I, omega aspect (k + 1 : ℕ) *
      (a + 2 * b * Real.sqrt (Real.sqrt (F k)) +
        Real.sqrt (512 / 9 : ℝ) * c / Real.sqrt (Real.sqrt (F k)))) ≤
      2.55 * a + 6.60 * b * Real.sqrt (Real.sqrt S) +
        27.82 * c / Real.sqrt (Real.sqrt S) := by
  intro S F
  let q := fun y : ℝ => Real.sqrt (Real.sqrt y)
  let u := fun k : ℕ => ((k + 1 : ℕ) : ℝ) / aspect
  let posCoeff := (1212 / 500 : ℝ) * b * q S
  let negCoeff := 8 * c / q S
  have Spos : 0 < S := by
    change 0 < Real.sqrt ((n : ℝ) ^ 2 + 2 * n)
    have npos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    positivity
  have qSpos : 0 < q S := by dsimp [q]; positivity
  have q_mul {y z : ℝ} (hy : 0 ≤ y) : q (y * z) = q y * q z := by
    simp only [q, Real.sqrt_mul hy, Real.sqrt_mul (Real.sqrt_nonneg y)]
  have q_pow {y : ℝ} (hy : 0 ≤ y) : q y = y ^ (1 / 4 : ℝ) := by
    dsimp [q]
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hy]
    norm_num
  have qfactor : q (100 / 99) ≤ (101 / 100 : ℝ) := by
    dsimp [q]
    apply (Real.sqrt_le_left (by norm_num)).2
    apply (Real.sqrt_le_left (by norm_num)).2
    norm_num
  have negFactor : Real.sqrt (512 / 9 : ℝ) ≤ 8 := by
    apply (Real.sqrt_le_left (by norm_num)).2
    norm_num
  have posCoeff_nn : 0 ≤ posCoeff := by dsimp [posCoeff]; positivity
  have negCoeff_nn : 0 ≤ negCoeff := by dsimp [negCoeff]; positivity
  have cell {k : ℕ} (hk : k ∈ I) :
      a + 2 * b * q (F k) + Real.sqrt (512 / 9 : ℝ) * c / q (F k) ≤
        linearShape a posCoeff negCoeff (u k) := by
    have u_pos : 0 < u k := by dsimp [u]; positivity
    obtain ⟨up, down⟩ := halfRadius_quarter_moments hn hA u_pos (hlo k hk) (hhi k hk)
    change q (F k) ≤ (6 / 5 : ℝ) * q ((100 / 99 : ℝ) * u k * S) at up
    change (q (F k))⁻¹ ≤ (q (u k * S))⁻¹ at down
    rw [q_mul (by positivity : (0 : ℝ) ≤ (100 / 99) * u k), q_mul (by norm_num : (0 : ℝ) ≤ 100 / 99)] at up
    have down' : (q (F k))⁻¹ ≤ (q (u k) * q S)⁻¹ :=
      down.trans_eq (congrArg Inv.inv (q_mul u_pos.le))
    have qUpos : 0 < q (u k) := by dsimp [q]; positivity
    have pos : 2 * b * q (F k) ≤ posCoeff * (u k) ^ (1 / 4 : ℝ) := by
      rw [← q_pow u_pos.le]
      have bound :
          (6 / 5 : ℝ) * (q (100 / 99) * q (u k) * q S) ≤
            (6 / 5 : ℝ) * ((101 / 100) * q (u k) * q S) := by
        gcongr
      exact (mul_le_mul_of_nonneg_left (up.trans bound) (by positivity)).trans_eq
        (by dsimp [posCoeff]; ring)
    have neg : Real.sqrt (512 / 9 : ℝ) * c / q (F k) ≤
        negCoeff * (u k) ^ (-1 / 4 : ℝ) := by
      rw [show (-1 / 4 : ℝ) = -(1 / 4) by ring, Real.rpow_neg u_pos.le, ← q_pow u_pos.le]
      simp only [div_eq_mul_inv]
      refine (mul_le_mul (mul_le_mul_of_nonneg_right negFactor hc) down'
        (by positivity) (by positivity)).trans_eq ?_
      simp only [mul_inv]
      dsimp [negCoeff]
      ring
    exact add_le_add (add_le_add le_rfl pos) neg
  change (∑ k ∈ I, omega aspect (k + 1 : ℕ) *
      (a + 2 * b * q (F k) + Real.sqrt (512 / 9 : ℝ) * c / q (F k))) ≤ _
  have major := sum_le_sum fun k hk =>
    mul_le_mul_of_nonneg_left (cell hk) (show 0 ≤ omega aspect (k + 1 : ℕ) by unfold omega; positivity)
  refine major.trans ((quarter_budget hp ha posCoeff_nn negCoeff_nn I).trans ?_)
  have posMargin : 0 ≤ b * q S := mul_nonneg hb qSpos.le
  have negMargin : 0 ≤ c / q S := div_nonneg hc qSpos.le
  calc
    _ = 2.55 * a + (2.66 * (1212 / 500)) * (b * q S) + (3.05 * 8) * (c / q S) := by
      dsimp only [posCoeff, negCoeff]
      ring
    _ ≤ 2.55 * a + 6.60 * (b * q S) + 27.82 * (c / q S) := by
      exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right (by norm_num) posMargin))
        (mul_le_mul_of_nonneg_right (by norm_num) negMargin)
    _ = _ := by change _ = 2.55 * a + 6.60 * b * q S + 27.82 * c / q S; ring

end

end OppermannP2
