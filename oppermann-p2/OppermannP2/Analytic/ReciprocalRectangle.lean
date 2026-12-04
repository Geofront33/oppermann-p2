import OppermannP2.Analytic.ReciprocalPhase
import LegendreP2.DyadicFullBudget
import LegendreP2.DyadicInverseRank
import LegendreP2.DyadicRankDistance

namespace OppermannP2

open Finset LegendreP2.Bilinear
open scoped BigOperators ComplexConjugate

noncomputable section

-- The symmetric sum decomposition adapts LegendreP2/DyadicFullDifference.lean.
private theorem ordered_pair_sum (B : Finset ℕ) (F : ℕ → ℕ → ℝ)
    (symm : ∀ u v, F u v = F v u) :
    ∑ u ∈ B, ∑ v ∈ B, F u v =
      ∑ u ∈ B, F u u + 2 * ∑ u ∈ B, ∑ v ∈ B.filter (u < ·), F u v := by
  classical
  let diag := fun u v => if u = v then F u v else 0
  let upper := fun u v => if u < v then F u v else 0
  have split (u v : ℕ) : F u v = diag u v + upper u v + upper v u := by
    rcases lt_trichotomy u v with huv | huv | huv
    · simp [diag, upper, huv, huv.ne, huv.asymm]
    · simp [diag, upper, huv]
    · simp [diag, upper, huv, huv.ne', huv.asymm, symm u v]
  have diagonal (u : ℕ) (hu : u ∈ B) : ∑ v ∈ B, diag u v = F u u := by simp [diag, hu]
  calc
    _ = ∑ u ∈ B, ∑ v ∈ B, (diag u v + upper u v + upper v u) :=
      sum_congr rfl fun u _ => sum_congr rfl fun v _ => split u v
    _ = (∑ u ∈ B, F u u) + (∑ u ∈ B, ∑ v ∈ B, upper u v) +
        (∑ v ∈ B, ∑ u ∈ B, upper u v) := by
      simp_rw [sum_add_distrib]
      rw [sum_congr rfl diagonal]
    _ = _ := by
      rw [sum_comm (f := fun v u => upper u v)]
      simp only [upper, sum_filter]
      ring

private def reciprocalCorrelation (T : ℕ) (t : ℝ) (b : ℕ → ℂ) (u v : ℕ) : ℝ :=
  ∑ m ∈ Ico T (2 * T), (shortRow t b m u * conj (shortRow t b m v)).re

private theorem reciprocal_correlation_bound {T u v : ℕ} (hT : 0 < T) (hu : 0 < u)
    (huv : u < v) {t : ℝ} (ht : t ≠ 0) (b : ℕ → ℂ) :
    let D := |t| * ((v : ℝ) - u) / ((u : ℝ) * v * T)
    reciprocalCorrelation T t b u v ≤
      ‖b u‖ * ‖b v‖ * ((8 / 3 : ℝ) * ((3 / 2 : ℝ) * Real.sqrt D + 4 * T / Real.sqrt D)) := by
  let C := t * ((v : ℝ) - u) / ((u : ℝ) * v)
  let D := |C| / T
  have hv : (u : ℝ) < v := by exact_mod_cast huv
  have den : 0 < (u : ℝ) * v := mul_pos (Nat.cast_pos.mpr hu) (Nat.cast_pos.mpr (hu.trans huv))
  have hC : C ≠ 0 := div_ne_zero (mul_ne_zero ht (sub_pos.mpr hv).ne') den.ne'
  dsimp only
  rw [show |t| * ((v : ℝ) - u) / ((u : ℝ) * v * T) = D by
    dsimp [C, D]
    rw [abs_div, abs_mul, abs_of_pos (sub_pos.mpr hv), abs_of_pos den]
    rw [div_div]]
  change reciprocalCorrelation T t b u v ≤
    ‖b u‖ * ‖b v‖ * ((8 / 3 : ℝ) * ((3 / 2 : ℝ) * Real.sqrt D + 4 * T / Real.sqrt D))
  unfold reciprocalCorrelation
  rw [← Complex.re_sum]
  have eqn :
      (∑ m ∈ Ico T (2 * T), shortRow t b m u * conj (shortRow t b m v)) =
        (b u * conj (b v)) * innerSum T C := by
    unfold innerSum
    rw [mul_sum]
    apply sum_congr rfl
    intro m hm
    have hm0 : (m : ℝ) ≠ 0 :=
      (Nat.cast_pos.mpr (hT.trans_le (mem_Ico.mp hm).1)).ne'
    have hu0 : (u : ℝ) ≠ 0 := (Nat.cast_pos.mpr hu).ne'
    have hv0 : (v : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hu.trans huv)).ne'
    have id : (u : ℝ) + ((v : ℝ) - u) = v := by ring
    have nonzero : (u : ℝ) + ((v : ℝ) - u) ≠ 0 := by rwa [id]
    have ph := reciprocal_phase_difference (t := t) hm0 hu0 nonzero
    rw [id] at ph
    simp only [shortRow, map_mul]
    calc
      _ = (b u * conj (b v)) * (phase (t / ((m : ℝ) * u)) *
          conj (phase (t / ((m : ℝ) * v)))) := by ring
      _ = _ := by rw [ph]
  rw [eqn]
  apply (Complex.re_le_norm _).trans
  rw [norm_mul, norm_mul, Complex.norm_conj]
  exact mul_le_mul_of_nonneg_left (reciprocal_phase_abs_bound hT hC)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))

/-- Fully expanding the second axis preserves the actual coefficient norms
and the exact reciprocal spacing. This is the Cauchy–Schwarz step in (D6). -/
theorem reciprocal_rectangle_square {T : ℕ} (hT : 0 < T) (A B : Finset ℕ)
    (asub : A ⊆ Ico T (2 * T)) (bpos : ∀ u ∈ B, 0 < u)
    (a b : ℕ → ℂ) {t : ℝ} (ht : t ≠ 0) :
    ‖∑ m ∈ A, a m * ∑ u ∈ B, shortRow t b m u‖ ^ 2 ≤
      (∑ m ∈ A, ‖a m‖ ^ 2) *
        ((T : ℝ) * (∑ u ∈ B, ‖b u‖ ^ 2) +
          2 * ∑ u ∈ B, ∑ v ∈ B.filter (u < ·),
            let D := |t| * ((v : ℝ) - u) / ((u : ℝ) * v * T)
            ‖b u‖ * ‖b v‖ * ((8 / 3 : ℝ) * ((3 / 2 : ℝ) * Real.sqrt D + 4 * T / Real.sqrt D))) := by
  let F := reciprocalCorrelation T t b
  let z := fun m => ∑ u ∈ B, shortRow t b m u
  have cauchy : ‖∑ m ∈ A, a m * z m‖ ^ 2 ≤
      (∑ m ∈ A, ‖a m‖ ^ 2) * (∑ m ∈ A, ‖z m‖ ^ 2) := by
    have tri := norm_sum_le A (fun m => a m * z m)
    simp only [norm_mul] at tri
    exact (pow_le_pow_left₀ (norm_nonneg _) tri 2).trans (sum_mul_sq_le_sq_mul_sq ..)
  have full := sum_le_sum_of_subset_of_nonneg asub (fun m _ _ => sq_nonneg ‖z m‖)
  have expanded : ∑ m ∈ Ico T (2 * T), ‖z m‖ ^ 2 = ∑ u ∈ B, ∑ v ∈ B, F u v := by
    dsimp only [z, F, reciprocalCorrelation]
    simp_rw [complex_sq_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro u _
    rw [sum_comm]
  have symm (u v : ℕ) : F u v = F v u := by
    apply sum_congr rfl
    intro m _
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have diag (u : ℕ) : F u u = (T : ℝ) * ‖b u‖ ^ 2 := by
    have h (m : ℕ) : (shortRow t b m u * conj (shortRow t b m u)).re = ‖b u‖ ^ 2 := by
      rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq, shortRow, norm_mul,
        phase_norm, mul_one]
    simp [F, reciprocalCorrelation, h, sum_const, nsmul_eq_mul, Nat.card_Ico,
      show 2 * T - T = T by omega]
  change ‖∑ m ∈ A, a m * z m‖ ^ 2 ≤ _
  apply cauchy.trans
  apply mul_le_mul_of_nonneg_left _ (sum_nonneg fun m _ => sq_nonneg ‖a m‖)
  apply full.trans
  rw [expanded, ordered_pair_sum B F symm]
  simp_rw [diag]
  rw [← mul_sum]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by norm_num : (0 : ℝ) ≤ 2))
  refine sum_le_sum fun u hu => sum_le_sum fun v hv => ?_
  exact reciprocal_correlation_bound hT (bpos u hu) (mem_filter.mp hv).2 ht b

/-- Separates the positive and negative spacing weights of the sharp
reciprocal phase bound on a dyadic axis. -/
theorem dyadic_reciprocal_pair_envelope {T P u v : ℕ} (hT : 0 < T) (hP : 0 < P)
    (hu : P ≤ u) (hv : v ≤ 2 * P) (huv : u < v) {t : ℝ} (ht : t ≠ 0) :
    let F := |t| / ((T : ℝ) * P)
    let d := (v : ℝ) - u
    let D := |t| * d / ((u : ℝ) * v * T)
    (8 / 3 : ℝ) * ((3 / 2 : ℝ) * Real.sqrt D + 4 * T / Real.sqrt D) ≤
      4 * Real.sqrt F * Real.sqrt (d / P) +
        ((64 / 3 : ℝ) * T * Real.sqrt P / Real.sqrt F) / Real.sqrt d := by
  intro F d
  let C := t * d / ((u : ℝ) * v)
  let Z := |C| / (T : ℝ)
  let numer := |t| * d
  have tp : (0 : ℝ) < T := by exact_mod_cast hT
  have pp : (0 : ℝ) < P := by exact_mod_cast hP
  have hu' : (P : ℝ) ≤ u := by exact_mod_cast hu
  have hv' : (v : ℝ) ≤ 2 * P := by exact_mod_cast hv
  have huv' : (u : ℝ) < v := by exact_mod_cast huv
  have dp : 0 < d := sub_pos.mpr huv'
  have fp : 0 < F := div_pos (abs_pos.mpr ht) (mul_pos tp pp)
  have up : (0 : ℝ) < u := pp.trans_le hu'
  have vp : (0 : ℝ) < v := up.trans huv'
  have numer_pos : 0 < numer := mul_pos (abs_pos.mpr ht) dp
  have rep : Z = numer / ((u : ℝ) * v * T) := by
    dsimp [Z, C, numer]
    rw [abs_div, abs_mul, abs_of_pos dp, abs_of_pos (mul_pos up vp), div_div]
  have lowDen : (P : ℝ) * P * T ≤ (u : ℝ) * v * T := by
    have hPb : (P : ℝ) ≤ v := hu'.trans huv'.le
    exact mul_le_mul_of_nonneg_right (mul_le_mul hu' hPb (by positivity) up.le) tp.le
  have highDen : (u : ℝ) * v * T ≤ 2 * (P : ℝ) * (2 * P) * T :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul (huv'.le.trans hv') hv' vp.le (by positivity)) tp.le
  have low : F * d / (4 * P) ≤ Z := by
    rw [rep, show F * d / (4 * P) = numer / (2 * (P : ℝ) * (2 * P) * T) by
      dsimp [F, numer]
      field_simp
      ring]
    exact div_le_div_of_nonneg_left numer_pos.le (by positivity) highDen
  have high : Z ≤ F * d / P := by
    rw [rep, show F * d / P = numer / ((P : ℝ) * P * T) by
      dsimp [F, numer]
      field_simp]
    exact div_le_div_of_nonneg_left numer_pos.le (by positivity) lowDen
  have positive := Real.sqrt_le_sqrt high
  rw [Real.sqrt_div (mul_nonneg fp.le dp.le), Real.sqrt_mul fp.le] at positive
  have scale_up : Real.sqrt F * Real.sqrt d / Real.sqrt P =
      Real.sqrt F * Real.sqrt (d / P) := by
    rw [Real.sqrt_div dp.le, mul_div_assoc]
  rw [scale_up] at positive
  have negative := Real.sqrt_le_sqrt low
  rw [Real.sqrt_div (mul_nonneg fp.le dp.le), Real.sqrt_mul fp.le,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt (4 : ℝ) = 2 by norm_num] at negative
  have invBound := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 4 * T by positivity)
    (show 0 < Real.sqrt F * Real.sqrt d / (2 * Real.sqrt P) by positivity) negative
  have scale_down : (4 : ℝ) * T / (Real.sqrt F * Real.sqrt d / (2 * Real.sqrt P)) =
      (8 * T * Real.sqrt P / Real.sqrt F) / Real.sqrt d := by
    field_simp
    ring
  rw [scale_down] at invBound
  have hZ : numer / ((u : ℝ) * v * T) = Z := rep.symm
  dsimp only
  rw [hZ]
  change (8 / 3 : ℝ) * ((3 / 2 : ℝ) * Real.sqrt Z + 4 * T / Real.sqrt Z) ≤ _
  have posBound := mul_le_mul_of_nonneg_left positive (by norm_num : (0 : ℝ) ≤ 3 / 2)
  refine (mul_le_mul_of_nonneg_left (add_le_add posBound invBound)
    (by norm_num : (0 : ℝ) ≤ 8 / 3)).trans_eq ?_
  ring

/-- Bounds the reciprocal correlation on a dyadic axis by its positive
and negative half moments in the spacing of the two support points. -/
theorem dyadic_reciprocal_pair_bound {T P u v : ℕ} (hT : 0 < T) (hP : 0 < P)
    (hu : P ≤ u) (hv : v ≤ 2 * P) (huv : u < v) {t : ℝ} (ht : t ≠ 0) :
    let F := |t| / ((T : ℝ) * P)
    let d := (v : ℝ) - u
    ‖innerSum T (t * d / ((u : ℝ) * v))‖ ≤
      4 * Real.sqrt F * Real.sqrt (d / P) +
        ((64 / 3 : ℝ) * T * Real.sqrt P / Real.sqrt F) / Real.sqrt d := by
  intro F d
  have dp : 0 < d := sub_pos.mpr (by exact_mod_cast huv : (u : ℝ) < v)
  have up : (0 : ℝ) < u := Nat.cast_pos.mpr (hP.trans_le hu)
  have vp : (0 : ℝ) < v := Nat.cast_pos.mpr ((hP.trans_le hu).trans huv)
  have cp : t * d / ((u : ℝ) * v) ≠ 0 := div_ne_zero (mul_ne_zero ht dp.ne') (mul_pos up vp).ne'
  apply (reciprocal_phase_abs_bound hT cp).trans
  rw [abs_div, abs_mul, abs_of_pos dp, abs_of_pos (mul_pos up vp), div_div]
  exact dyadic_reciprocal_pair_envelope hT hP hu hv huv ht

/-- The expanded dyadic mode with the exact Cauchy–Schwarz norm on
the first axis and a count on the second. -/
theorem dyadic_reciprocal_rectangle_square_of_norm {T P : ℕ} (hT : 0 < T) (hP : 0 < P) (A B : Finset ℕ)
    (asub : A ⊆ Ico T (2 * T)) (bsub : B ⊆ Ico P (2 * P)) (a b : ℕ → ℂ)
    (bb : ∀ u ∈ B, ‖b u‖ ≤ 1) {t : ℝ} (ht : t ≠ 0) :
    let F := |t| / ((T : ℝ) * P)
    ‖∑ m ∈ A, a m * ∑ u ∈ B, shortRow t b m u‖ ^ 2 ≤
      (∑ m ∈ A, ‖a m‖ ^ 2) * ((B.card : ℝ) * T + 4 * Real.sqrt F * (B.card : ℝ) ^ 2 +
        ((512 / 9 : ℝ) * T * Real.sqrt P / Real.sqrt F) * (B.card : ℝ) * Real.sqrt B.card) := by
  intro F
  let H := 4 * Real.sqrt F
  let L := (64 / 3 : ℝ) * T * Real.sqrt P / Real.sqrt F
  let Z := fun u v : ℕ => |t| * ((v : ℝ) - u) / ((u : ℝ) * v * T)
  let K := fun u v : ℕ =>
    ‖b u‖ * ‖b v‖ * ((8 / 3 : ℝ) * ((3 / 2 : ℝ) * Real.sqrt (Z u v) + 4 * T / Real.sqrt (Z u v)))
  have bpos (u : ℕ) (hu : u ∈ B) : 0 < u := hP.trans_le (mem_Ico.mp (bsub hu)).1
  have square := reciprocal_rectangle_square hT A B asub bpos a b ht
  change _ ≤ (∑ m ∈ A, ‖a m‖ ^ 2) *
    ((T : ℝ) * (∑ u ∈ B, ‖b u‖ ^ 2) + 2 * ∑ u ∈ B, ∑ v ∈ B.filter (u < ·), K u v) at square
  have size (S : Finset ℕ) (f : ℕ → ℂ) (hf : ∀ m ∈ S, ‖f m‖ ≤ 1) :
      (∑ m ∈ S, ‖f m‖ ^ 2) ≤ (S.card : ℝ) := by
    simpa using sum_le_sum (s := S) (fun m hm =>
      show ‖f m‖ ^ 2 ≤ (1 : ℝ) by nlinarith [hf m hm, norm_nonneg (f m)])
  have upper (u : ℕ) (hu : u ∈ B) (v : ℕ) (hv : v ∈ B.filter (u < ·)) :
      K u v ≤ H * Real.sqrt (((v - u : ℕ) : ℝ) / P) + L * (Real.sqrt ((v - u : ℕ) : ℝ))⁻¹ := by
    obtain ⟨hv, huv⟩ := mem_filter.mp hv
    have cost := dyadic_reciprocal_pair_envelope (t := t) hT hP (mem_Ico.mp (bsub hu)).1
      (mem_Ico.mp (bsub hv)).2.le huv ht
    have coeff : ‖b u‖ * ‖b v‖ ≤ 1 := by
      simpa using mul_le_mul (bb u hu) (bb v hv) (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
    have cost' : (8 / 3 : ℝ) * ((3 / 2 : ℝ) * Real.sqrt (Z u v) + 4 * T / Real.sqrt (Z u v)) ≤
        H * Real.sqrt (((v - u : ℕ) : ℝ) / P) + L * (Real.sqrt ((v - u : ℕ) : ℝ))⁻¹ := by
      rw [Nat.cast_sub huv.le]
      simpa only [div_eq_mul_inv, H, L, Z, F] using cost
    dsimp [K]
    refine (mul_le_mul_of_nonneg_left cost' (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans ?_
    exact mul_le_of_le_one_left (by positivity) coeff
  have raw := sum_le_sum fun u hu => sum_le_sum fun v hv => upper u hu v hv
  simp only [sum_add_distrib, ← mul_sum] at raw
  have pos := LegendreP2.DyadicSpacing.full_positive B hP bsub
  have rootTwo : (1 : ℝ) ≤ Real.sqrt 2 := by rw [Real.one_le_sqrt]; norm_num
  have pos' := pos.trans (div_le_div_of_nonneg_left (sq_nonneg (B.card : ℝ))
    (by norm_num : (0 : ℝ) < 2) (by linarith only [rootTwo]))
  have neg := LegendreP2.DyadicSpacing.full_negative B
  have allPairs := raw.trans (add_le_add (mul_le_mul_of_nonneg_left pos' (by dsimp [H]; positivity))
    (mul_le_mul_of_nonneg_left neg (by dsimp [L]; positivity)))
  have bound := add_le_add
    (mul_le_mul_of_nonneg_left (size B b bb) (Nat.cast_nonneg T : (0 : ℝ) ≤ T))
    (mul_le_mul_of_nonneg_left allPairs (by norm_num : (0 : ℝ) ≤ 2))
  have bound' := mul_le_mul_of_nonneg_left bound
    (sum_nonneg fun m _ => sq_nonneg ‖a m‖ : 0 ≤ ∑ m ∈ A, ‖a m‖ ^ 2)
  refine square.trans (by
    refine bound'.trans_eq ?_
    dsimp only [H, L]
    ring)

/-- The support-count form of the fully expanded dyadic mode bound. -/
theorem dyadic_reciprocal_rectangle_square {T P : ℕ} (hT : 0 < T) (hP : 0 < P) (A B : Finset ℕ)
    (asub : A ⊆ Ico T (2 * T)) (bsub : B ⊆ Ico P (2 * P)) (a b : ℕ → ℂ)
    (ba : ∀ m ∈ A, ‖a m‖ ≤ 1) (bb : ∀ u ∈ B, ‖b u‖ ≤ 1) {t : ℝ} (ht : t ≠ 0) :
    let F := |t| / ((T : ℝ) * P)
    ‖∑ m ∈ A, a m * ∑ u ∈ B, shortRow t b m u‖ ^ 2 ≤
      (A.card : ℝ) * ((B.card : ℝ) * T + 4 * Real.sqrt F * (B.card : ℝ) ^ 2 +
        ((512 / 9 : ℝ) * T * Real.sqrt P / Real.sqrt F) * (B.card : ℝ) * Real.sqrt B.card) := by
  intro F
  have count : (∑ m ∈ A, ‖a m‖ ^ 2) ≤ (A.card : ℝ) := by
    simpa using sum_le_sum (s := A) (fun m hm =>
      show ‖a m‖ ^ 2 ≤ (1 : ℝ) by nlinarith [ba m hm, norm_nonneg (a m)])
  exact (dyadic_reciprocal_rectangle_square_of_norm hT hP A B asub bsub a b bb ht).trans
    (mul_le_mul_of_nonneg_right count (by positivity))

/-- The nonzero mode bound with a weighted Cauchy–Schwarz axis. -/
theorem dyadic_reciprocal_rectangle_bound_of_norm {T P : ℕ} (hT : 0 < T) (hP : 0 < P) (A B : Finset ℕ)
    (asub : A ⊆ Ico T (2 * T)) (bsub : B ⊆ Ico P (2 * P)) (a b : ℕ → ℂ)
    (bb : ∀ u ∈ B, ‖b u‖ ≤ 1) {t ρ σ : ℝ} (ht : t ≠ 0)
    (rho : 0 ≤ ρ) (sigma : 0 ≤ σ) (ac : (∑ m ∈ A, ‖a m‖ ^ 2) ≤ σ * T)
    (bc : (B.card : ℝ) ≤ ρ * P) :
    let F := |t| / ((T : ℝ) * P)
    ‖∑ m ∈ A, a m * ∑ u ∈ B, shortRow t b m u‖ ≤
      Real.sqrt (ρ * σ) * ((P : ℝ) * T / Real.sqrt P +
        2 * Real.sqrt ρ * P * Real.sqrt T * F ^ (1 / 4 : ℝ) +
        Real.sqrt (512 / 9 : ℝ) * ρ ^ (1 / 4 : ℝ) * P * T / F ^ (1 / 4 : ℝ)) := by
  intro F
  have p : (0 : ℝ) < P := Nat.cast_pos.mpr hP
  have tpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have fpos : 0 < F := div_pos (abs_pos.mpr ht) (mul_pos tpos p)
  exact LegendreP2.TruncatedDifference.full_density p tpos fpos rho sigma
    (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _) ac bc
    (dyadic_reciprocal_rectangle_square_of_norm hT hP A B asub bsub a b bb ht)

/-- The three normalized terms of (D6) at one nonzero frequency. -/
theorem dyadic_reciprocal_rectangle_bound {T P : ℕ} (hT : 0 < T) (hP : 0 < P) (A B : Finset ℕ)
    (asub : A ⊆ Ico T (2 * T)) (bsub : B ⊆ Ico P (2 * P)) (a b : ℕ → ℂ)
    (ba : ∀ m ∈ A, ‖a m‖ ≤ 1) (bb : ∀ u ∈ B, ‖b u‖ ≤ 1) {t ρ σ : ℝ} (ht : t ≠ 0)
    (rho : 0 ≤ ρ) (sigma : 0 ≤ σ) (ac : (A.card : ℝ) ≤ σ * T) (bc : (B.card : ℝ) ≤ ρ * P) :
    let F := |t| / ((T : ℝ) * P)
    ‖∑ m ∈ A, a m * ∑ u ∈ B, shortRow t b m u‖ ≤
      Real.sqrt (ρ * σ) * ((P : ℝ) * T / Real.sqrt P +
        2 * Real.sqrt ρ * P * Real.sqrt T * F ^ (1 / 4 : ℝ) +
        Real.sqrt (512 / 9 : ℝ) * ρ ^ (1 / 4 : ℝ) * P * T / F ^ (1 / 4 : ℝ)) := by
  intro F
  have p : (0 : ℝ) < P := Nat.cast_pos.mpr hP
  have tpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have fpos : 0 < F := div_pos (abs_pos.mpr ht) (mul_pos tpos p)
  exact LegendreP2.TruncatedDifference.full_density p tpos fpos rho sigma
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) ac bc
    (dyadic_reciprocal_rectangle_square hT hP A B asub bsub a b ba bb ht)

end

end OppermannP2
