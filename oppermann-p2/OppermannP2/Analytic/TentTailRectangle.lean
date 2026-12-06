import OppermannP2.Analytic.HalfTentRectangle
import OppermannP2.Analytic.TentTailBilinear

/-! Summation of the all-frequency A4 estimate for a triangular window.
This is the rectangle bound underlying the high-window argument. -/

namespace OppermannP2.TentTailBilinear

open Finset Real LegendreP2.Bilinear LegendreP2.TentFourier
open scoped ComplexConjugate

noncomputable section

abbrev fourthRoot (x : ℝ) : ℝ := sqrt (sqrt x)

private theorem fourthRoot_mul {x y : ℝ} (hx : 0 ≤ x) :
    fourthRoot (x*y) = fourthRoot x * fourthRoot y := by
  simp only [fourthRoot, sqrt_mul hx, sqrt_mul (sqrt_nonneg x)]

private theorem fourthRoot_eq {x : ℝ} (hx : 0 ≤ x) :
    fourthRoot x = x ^ (1/4:ℝ) := by
  unfold fourthRoot
  rw [sqrt_eq_rpow, sqrt_eq_rpow, ← rpow_mul hx]
  norm_num

def modeBudget (k : ℕ) (D B B₃ : ℝ) : ℝ :=
  2 * B + 12 * B * fourthRoot ((k:ℝ)*B/D) + 23 * sqrt (B*B₃) / fourthRoot k

private theorem modeBudget_nonneg {D B B₃ : ℝ} (hB : 0 ≤ B) (k : ℕ) :
    0 ≤ modeBudget k D B B₃ := by
  unfold modeBudget fourthRoot
  positivity

/-- Sum the A4 frequency estimates with the triangular Fourier envelope.
The reciprocal term uses `k ≥ 1` and the zeroth moment. -/
theorem frequency_budget {D r B B₃ : ℝ} (hD : 0 < D) (hr : 0 < r)
    (hB : 0 ≤ B) (radius : fourthRoot (B/r) ≤ 1/1000) (I : Finset ℕ) :
    (∑ k ∈ I, omega (D/r) (k+1:ℕ) * modeBudget (k+1) D B B₃) ≤
      (5.1+0.03192)*B + 58.65*sqrt (B*B₃) := by
  let A := 2*B+23*sqrt (B*B₃)
  let C := 12*B*fourthRoot (B/r)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hC : 0 ≤ C := by dsimp [C, fourthRoot]; positivity
  have oneRoot {x : ℝ} (hx : 1 ≤ x) : 1 ≤ sqrt x := by
    simpa only [sqrt_one] using sqrt_le_sqrt hx
  have estimate (k : ℕ) :
      modeBudget (k+1) D B B₃ ≤ linearShape A C 0 (((k+1:ℕ):ℝ)/(D/r)) := by
    let f := ((k+1:ℕ):ℝ)/(D/r)
    have hfn : 0 ≤ f := by dsimp [f]; positivity
    have phase : fourthRoot (((k+1:ℕ):ℝ)*B/D) = fourthRoot (B/r) * f^(1/4:ℝ) := by
      rw [← fourthRoot_eq hfn, ← fourthRoot_mul (by positivity)]
      congr 1
      dsimp [f]
      field_simp
    have divisor : 1 ≤ fourthRoot (((k+1:ℕ):ℝ)) := by
      exact oneRoot (oneRoot (by exact_mod_cast (Nat.succ_le_succ (Nat.zero_le k))))
    have old : 23*sqrt (B*B₃) / fourthRoot (((k+1:ℕ):ℝ)) ≤ 23*sqrt (B*B₃) :=
      div_le_self (by positivity) divisor
    unfold modeBudget linearShape
    rw [phase, zero_mul, add_zero]
    change 2*B + 12*B*(fourthRoot (B/r)*f^(1/4:ℝ)) +
      23*sqrt (B*B₃) / fourthRoot (((k+1:ℕ):ℝ)) ≤ A + C*f^(1/4:ℝ)
    calc
      _ ≤ 2*B + 12*B*(fourthRoot (B/r)*f^(1/4:ℝ)) + 23*sqrt (B*B₃) :=
        add_le_add le_rfl old
      _ = _ := by dsimp [A,C]; ring
  have sums := sum_le_sum fun k (_ : k ∈ I) =>
    mul_le_mul_of_nonneg_left (estimate k) (show 0 ≤ omega (D/r) (k+1:ℕ) by unfold omega; positivity)
  exact sums.trans ((quarter_budget (div_pos hD hr) hA hC (show (0:ℝ) ≤ 0 from le_rfl) I).trans (by
    dsimp [A,C]
    have gain := mul_le_mul_of_nonneg_left radius hB
    nlinarith only [gain]))

private theorem rectPhase_conj (I J : Finset ℕ) (u v : ℕ → ℂ) (k : ℤ) (x : ℝ) :
    conj (rectPhase I J u v k x) = rectPhase I J (fun m => conj (u m)) (fun l => conj (v l)) (-k) x := by
  have phaseConj (s : ℝ) : conj (phase s) = phase (-s) := by
    have unit : phase 0 = 1 := by simp [phase]
    simpa only [unit, one_mul, zero_sub] using phase_difference 0 s
  simp only [rectPhase, map_sum, map_mul, phaseConj, Int.cast_neg, neg_mul]

def complexTentRectangle (width A : ℕ) (I J : Finset ℕ) (a b : ℕ → ℂ) : ℂ :=
  ∑ p ∈ I, ∑ d ∈ J, a p * b d * (halfTentDivisorDiscrepancy width A (p*d):ℂ)

private theorem complexModesSum {width A : ℕ} (hwidth : 2 ≤ width)
    (I J : Finset ℕ) (a b : ℕ → ℂ)
    (pp : ∀ p ∈ I, 0 < p) (dd : ∀ d ∈ J, 0 < d) :
    HasSum (rectMode I J a b (halfRadius width) ((A:ℝ) + halfRadius width))
      (complexTentRectangle width A I J a b) := by
  unfold rectMode complexTentRectangle
  apply hasSum_sum
  intro p hp
  apply hasSum_sum
  intro d hd
  exact (halfTent_discrepancy_series hwidth (Nat.mul_pos (pp p hp) (dd d hd))).mul_left _

private theorem complexUnitCoeffs (u : ℕ → ℂ) (I : Finset ℕ) {N : ℝ} (hn : 0 < N)
    (axis : ∀ p ∈ I, N ≤ p ∧ (p:ℝ) ≤ 2*N) (bound : ∀ p ∈ I, ‖u p‖ ≤ 1) :
    (∀ p ∈ I, ‖u p*N/p‖ ≤ 1) ∧ (∀ p ∈ I, ‖u p*(p:ℂ)/(2*N)‖ ≤ 1) := by
  constructor <;> intro p hp
  · rw [norm_div, norm_mul, Complex.norm_natCast, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hn, div_le_one (hn.trans_le (axis p hp).1)]
    exact (mul_le_of_le_one_left hn.le (bound p hp)).trans (axis p hp).1
  · simp only [norm_div, norm_mul, Complex.norm_natCast, Complex.norm_real,
      Real.norm_eq_abs, Complex.norm_ofNat, abs_of_pos hn]
    rw [div_le_one (by positivity)]
    exact (mul_le_of_le_one_left (Nat.cast_nonneg p) (bound p hp)).trans (axis p hp).2

/-- The all-frequency bound for a dyadic rectangle with complex
coefficients. Instantiate `width := H` for the subwindow starting at
`A` with length `H`; the tent radius is `⌊H/2⌋`. -/
theorem rectangle_complex_large {width A T P : ℕ}
    (hwidth : 2 ≤ width) (hT : 0 < T) (hP : 0 < P)
    {X B B₃ : ℝ} (hX : 0 < X) (hB : 0 < B) (hB₃ : 0 ≤ B₃)
    (left : X/2 ≤ (A:ℝ)) (right : (A:ℝ) + 2*(halfRadius width:ℝ) ≤ 2*X)
    (large : B < (T:ℝ)*P) (balance : (T:ℝ)*P*T ≤ B^2)
    (positiveScale : X*((T:ℝ)*P)^4*P ≤ B^7)
    (reciprocalScale : ((T:ℝ)*P)^3*P ≤ X*B₃^2)
    (radius : fourthRoot (B/(halfRadius width:ℝ)) ≤ 1/1000)
    (a b : ℕ → ℂ) (ha : ∀ p ∈ Ico T (2*T), ‖a p‖ ≤ 1)
    (hb : ∀ d ∈ Ico P (2*P), ‖b d‖ ≤ 1) :
    ‖complexTentRectangle width A (Ico T (2*T)) (Ico P (2*P)) a b‖ ≤
      (5.1+0.03192)*B + 58.65*sqrt (B*B₃) := by
  let I := Ico T (2*T)
  let J := Ico P (2*P)
  let r := halfRadius width
  let center : ℝ := A + r
  let D : ℝ := T*P
  let f := rectMode I J a b r center
  have hr : 0 < r := by dsimp [r, halfRadius]; omega
  have hrr : 0 < (r:ℝ) := by exact_mod_cast hr
  have hTr : 0 < (T:ℝ) := by exact_mod_cast hT
  have hPr : 0 < (P:ℝ) := by exact_mod_cast hP
  have hD : 0 < D := mul_pos hTr hPr
  have pp (p : ℕ) (hp : p ∈ I) : 0 < p := hT.trans_le (mem_Ico.mp hp).1
  have dd (d : ℕ) (hd : d ∈ J) : 0 < d := hP.trans_le (mem_Ico.mp hd).1
  have axis (M q : ℕ) (hq : q ∈ Ico M (2*M)) : (M:ℝ) ≤ q ∧ (q:ℝ) ≤ 2*M := by
    exact ⟨by exact_mod_cast (mem_Ico.mp hq).1, by exact_mod_cast (mem_Ico.mp hq).2.le⟩
  have wp := complexUnitCoeffs a I hTr (axis T) ha
  have wd := complexUnitCoeffs b J hPr (axis P) hb
  have point_pos (k : ℕ) (hk : 0 < k) {y : ℝ} (hy : y ∈ Set.Icc (center-r) (center+r))
      (u v : ℕ → ℂ) (hu : ∀ p ∈ I, ‖u p‖ ≤ 1) (hv : ∀ d ∈ J, ‖v d‖ ≤ 1) :
      ‖rectPhase I J u v (k:ℤ) y‖ ≤ modeBudget k D B B₃ := by
    have lower : X/2 ≤ y := by
      have h := hy.1
      dsimp [center] at h
      linarith only [left,h]
    have upper : y ≤ 2*X := by
      have h := hy.2
      dsimp [center] at h
      linarith only [right,h]
    have eq_phase : rectPhase I J u v (k:ℤ) y =
        ∑ p ∈ I, u p * ∑ d ∈ J, shortRow ((k:ℝ)*y) v p d := by
      unfold rectPhase
      apply sum_congr rfl
      intro p _
      rw [mul_sum]
      apply sum_congr rfl
      intro d _
      simp only [Int.cast_natCast, shortRow, Nat.cast_mul, mul_div_assoc, mul_assoc]
    rw [eq_phase]
    simpa only [div_one, mul_one, modeBudget, fourthRoot, D, I, J] using
      rectangle_all_frequencies hT hP hk (e := 1) (by norm_num) hX hB hB₃
        lower upper large balance positiveScale (by simpa only [one_mul] using reciprocalScale) u v hu hv
  have point (i : ℕ) (k : ℤ) (hk : k = (i+1:ℕ) ∨ k = -(i+1:ℕ))
      {y : ℝ} (hy : y ∈ Set.Icc (center-r) (center+r))
      (u v : ℕ → ℂ) (hu : ∀ p ∈ I, ‖u p‖ ≤ 1) (hv : ∀ d ∈ J, ‖v d‖ ≤ 1) :
      ‖rectPhase I J u v k y‖ ≤ modeBudget (i+1) D B B₃ := by
    rcases hk with rfl | rfl
    · exact point_pos (i+1) (by omega) hy u v hu hv
    · rw [← Complex.norm_conj]
      rw [rectPhase_conj, neg_neg]
      exact point_pos (i+1) (by omega) hy _ _
        (fun p hp => by simpa only [Complex.norm_conj] using hu p hp)
        (fun d hd => by simpa only [Complex.norm_conj] using hv d hd)
  have single (i : ℕ) (k : ℤ) (hk : k = (i+1:ℕ) ∨ k = -(i+1:ℕ)) :
      ‖f k‖ ≤ omega (D/r) (i+1:ℕ) * modeBudget (i+1) D B B₃ / 2 := by
    have nonzero : k ≠ 0 := by rcases hk with rfl | rfl <;> omega
    have habs : |(k:ℝ)| = ((i+1:ℕ):ℝ) := by
      rcases hk with rfl | rfl
      · simp only [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (i+1))]
      · simp only [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (i+1))]
    rw [← habs]
    apply combine_modes hrr hTr hPr (abs_ne_zero.mpr (Int.cast_ne_zero.mpr nonzero))
      (modeBudget_nonneg hB.le _)
    · apply low_mode_bound hr I J _ _ pp dd nonzero hTr hPr
      exact fun y hy => point i k hk hy _ _ wp.1 wd.1
    · rw [sq_abs]
      apply high_mode_bound I J _ _ hTr hPr
      exact fun y hy => point i k hk hy _ _ wp.2 wd.2
  have zero : f 0 = 0 := by simp [f, rectMode, halfTentHighMode]
  have cells (i : ℕ) :
      ‖f (i+1:ℕ)‖ + ‖f (-(i+1:ℕ):ℤ)‖ ≤ omega (D/r) (i+1:ℕ) * modeBudget (i+1) D B B₃ := by
    linarith only [single i (i+1:ℕ) (Or.inl rfl), single i (-(i+1:ℕ)) (Or.inr rfl)]
  exact signed_sum_le (complexModesSum (A := A) hwidth I J a b pp dd) zero _
    (fun i => frequency_budget hD hrr hB.le radius (range i)) cells

/-- The triangular-window discrepancy, including rectangles whose
number of cells fits the budget directly. -/
theorem rectangle_complex {width A T P : ℕ} (hwidth : 2 ≤ width) (hT : 0 < T) (hP : 0 < P)
    {X B B₃ : ℝ} (hX : 0 < X) (hB : 0 < B) (hB₃ : 0 ≤ B₃)
    (left : X/2 ≤ (A:ℝ)) (right : (A:ℝ) + 2*(halfRadius width:ℝ) ≤ 2*X)
    (balance : (T:ℝ)*P*T ≤ B^2) (positiveScale : X*((T:ℝ)*P)^4*P ≤ B^7)
    (reciprocalScale : ((T:ℝ)*P)^3*P ≤ X*B₃^2)
    (radius : fourthRoot (B/(halfRadius width:ℝ)) ≤ 1/1000)
    (a b : ℕ → ℂ) (ha : ∀ p ∈ Ico T (2*T), ‖a p‖ ≤ 1)
    (hb : ∀ d ∈ Ico P (2*P), ‖b d‖ ≤ 1) :
    ‖complexTentRectangle width A (Ico T (2*T)) (Ico P (2*P)) a b‖ ≤
      (5.1+0.03192)*B + 58.65*sqrt (B*B₃) := by
  by_cases large : B < (T:ℝ)*P
  · exact rectangle_complex_large hwidth hT hP hX hB hB₃ left right large balance positiveScale
      reciprocalScale radius a b ha hb
  · have cell (p d : ℕ) (hp : p ∈ Ico T (2*T)) (hd : d ∈ Ico P (2*P)) :
        ‖a p * b d * (halfTentDivisorDiscrepancy width A (p*d):ℂ)‖ ≤ 1 := by
      have pos := Nat.mul_pos (hT.trans_le (mem_Ico.mp hp).1) (hP.trans_le (mem_Ico.mp hd).1)
      have disc : |halfTentDivisorDiscrepancy width A (p*d)| ≤ 1 :=
        (halfTent_discrepancy_bound hwidth pos).trans (min_le_left _ _)
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul (mul_le_mul (ha p hp) (hb d hd) (norm_nonneg _) zero_le_one)
        disc (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
    have count : ‖complexTentRectangle width A (Ico T (2*T)) (Ico P (2*P)) a b‖ ≤ (T:ℝ)*P := by
      unfold complexTentRectangle
      calc
        _ ≤ ∑ p ∈ Ico T (2*T), ∑ d ∈ Ico P (2*P),
            ‖a p * b d * (halfTentDivisorDiscrepancy width A (p*d):ℂ)‖ :=
          (norm_sum_le ..).trans (sum_le_sum fun p _ => norm_sum_le ..)
        _ ≤ ∑ _ ∈ Ico T (2*T), ∑ _ ∈ Ico P (2*P), (1:ℝ) :=
          sum_le_sum fun p hp => sum_le_sum fun d hd => cell p d hp hd
        _ = _ := by
          simp only [sum_const, Nat.card_Ico, show 2*T-T=T by omega,
            show 2*P-P=P by omega, nsmul_eq_mul, mul_one]
    refine count.trans ((not_lt.mp large).trans ?_)
    nlinarith only [hB.le, sqrt_nonneg (B*B₃)]

/-- The same triangular-window estimate expressed using real weights. -/
theorem rectangle_discrepancy {width A T P : ℕ} (hwidth : 2 ≤ width)
    (hT : 0 < T) (hP : 0 < P) {X B B₃ : ℝ} (hX : 0 < X) (hB : 0 < B) (hB₃ : 0 ≤ B₃)
    (left : X/2 ≤ (A:ℝ)) (right : (A:ℝ) + 2*(halfRadius width:ℝ) ≤ 2*X)
    (balance : (T:ℝ)*P*T ≤ B^2) (positiveScale : X*((T:ℝ)*P)^4*P ≤ B^7)
    (reciprocalScale : ((T:ℝ)*P)^3*P ≤ X*B₃^2)
    (radius : fourthRoot (B/(halfRadius width:ℝ)) ≤ 1/1000)
    (w c : ℕ → ℝ) (hw : ∀ p ∈ Ico T (2*T), |w p| ≤ 1)
    (hc : ∀ d ∈ Ico P (2*P), |c d| ≤ 1) :
    |halfTentRectangle width A (Ico T (2*T)) (Ico P (2*P)) w c| ≤
      (5.1+0.03192)*B + 58.65*sqrt (B*B₃) := by
  have bound := rectangle_complex hwidth hT hP hX hB hB₃ left right balance positiveScale
    reciprocalScale radius (fun p => (w p:ℂ)) (fun d => (c d:ℂ))
    (fun p hp => by simpa only [Complex.norm_real, Real.norm_eq_abs] using hw p hp)
    (fun d hd => by simpa only [Complex.norm_real, Real.norm_eq_abs] using hc d hd)
  have converted : complexTentRectangle width A (Ico T (2*T)) (Ico P (2*P))
      (fun p => (w p:ℂ)) (fun d => (c d:ℂ)) =
      (halfTentRectangle width A (Ico T (2*T)) (Ico P (2*P)) w c:ℂ) := by
    unfold complexTentRectangle halfTentRectangle
    push_cast
    rfl
  rwa [converted, Complex.norm_real, Real.norm_eq_abs] at bound

/-- Aggregate a family of rectangles using the separate reciprocal
budget. The family coefficient is paid six times in the high-window
sieve. -/
theorem sixfold_of_moments {ι : Type*} (I : Finset ι) (loss B B₃ : ι → ℝ)
    {mass coefficient : ℝ} (massNonneg : 0 ≤ mass) (coefficientGe : 1 ≤ coefficient)
    (cell : ∀ i ∈ I, loss i ≤ (5.1+0.03192)*B i + 58.65*sqrt (B i*B₃ i))
    (bulk : (∑ i ∈ I, B i) ≤ coefficient*mass)
    (reciprocal : 58.65*(∑ i ∈ I, sqrt (B i*B₃ i)) ≤ 0.059*mass) :
    (∑ i ∈ I, loss i) ≤ 6*coefficient*mass := by
  calc
    _ ≤ ∑ i ∈ I, ((5.1+0.03192)*B i + 58.65*sqrt (B i*B₃ i)) :=
      sum_le_sum cell
    _ = (5.1+0.03192)*(∑ i ∈ I, B i) + 58.65*(∑ i ∈ I, sqrt (B i*B₃ i)) := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    _ ≤ (5.1+0.03192)*(coefficient*mass) + 0.059*mass :=
      add_le_add (mul_le_mul_of_nonneg_left bulk (by norm_num)) reciprocal
    _ ≤ _ := by
      have reserve := mul_le_mul_of_nonneg_right coefficientGe massNonneg
      nlinarith only [reserve, massNonneg]

end

end OppermannP2.TentTailBilinear
