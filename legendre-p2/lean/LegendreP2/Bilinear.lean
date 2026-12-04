module

public import LegendreP2.Salt.VdCorput2
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace LegendreP2.Bilinear
open scoped BigOperators ComplexConjugate

noncomputable section

/-- The manuscript's discrepancy for multiples of d in (u,v]. -/
def remainder (u v d : ℝ) : ℝ :=
  (⌊v/d⌋ : ℤ) - (⌊u/d⌋ : ℤ) - (v-u)/d

theorem remainder_eq_fract (u v d : ℝ) :
    remainder u v d = Int.fract (u/d) - Int.fract (v/d) := by
  unfold remainder
  rw [sub_div]
  linarith [Int.fract_add_floor (u/d), Int.fract_add_floor (v/d)]

theorem abs_remainder_lt_one (u v d : ℝ) : |remainder u v d| < 1 := by
  rw [remainder_eq_fract, abs_lt]
  constructor
  · linarith [Int.fract_nonneg (u/d), Int.fract_lt_one (v/d)]
  · linarith [Int.fract_nonneg (v/d), Int.fract_lt_one (u/d)]

/-- Both rectangle axes use exactly the integer ranges of the manuscript. -/
theorem trivial_rectangle (M L e : ℕ) (u v : ℝ) (a b : ℕ → ℂ)
    (ha : ∀ m ∈ Finset.Ico M (2*M), ‖a m‖ ≤ 1)
    (hb : ∀ l ∈ Finset.Ico L (2*L), ‖b l‖ ≤ 1) :
    ‖∑ m ∈ Finset.Ico M (2*M), ∑ l ∈ Finset.Ico L (2*L),
      a m * b l * (remainder u v (e*m*l) : ℂ)‖ ≤ (M:ℝ)*L := by
  calc
    _ ≤ ∑ m ∈ Finset.Ico M (2*M), ‖∑ l ∈ Finset.Ico L (2*L),
          a m * b l * (remainder u v (e*m*l) : ℂ)‖ := norm_sum_le ..
    _ ≤ ∑ m ∈ Finset.Ico M (2*M), ∑ l ∈ Finset.Ico L (2*L), (1:ℝ) := by
      apply Finset.sum_le_sum
      intro m hm
      apply (norm_sum_le ..).trans
      apply Finset.sum_le_sum
      intro l hl
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_one₀ (mul_le_one₀ (ha m hm) (norm_nonneg _) (hb l hl))
        (abs_nonneg _) (abs_remainder_lt_one ..).le
    _ = _ := by simp [two_mul]

private theorem sum_cauchy {ι : Type*} (s : Finset ι) (a f : ι → ℂ) :
    ‖∑ i ∈ s, a i * f i‖^2 ≤ (∑ i ∈ s, ‖a i‖^2) * ∑ i ∈ s, ‖f i‖^2 := by
  have h := norm_sum_le s (fun i => a i * f i)
  simp only [norm_mul] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq s (fun i => ‖a i‖) (fun i => ‖f i‖))

theorem complex_sq_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    ‖∑ i ∈ s, f i‖^2 = ∑ i ∈ s, ∑ j ∈ s, (f i * conj (f j)).re := by
  calc
    _ = ((∑ i ∈ s, f i) * conj (∑ i ∈ s, f i)).re := by
      rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    _ = _ := by simp [map_sum, Finset.sum_mul_sum, Complex.re_sum]

/-- Averaging row translates followed by two Cauchy--Schwarz inequalities.
The sum over the long axis stays inside each cross-correlation. -/
private theorem differencing_of_translates {ι κ τ : Type*} (rows : Finset ι)
    (domain : Finset κ) (shifts : Finset τ) (a z : ι → ℂ) (f : ι → κ → τ → ℂ)
    (translated : ∀ i r, r ∈ shifts → ∑ l ∈ domain, f i l r = z i) :
    (shifts.card:ℝ)^2 * ‖∑ i ∈ rows, a i * z i‖^2 ≤
      ((∑ i ∈ rows, ‖a i‖^2) * domain.card) *
        ∑ r ∈ shifts, ∑ s ∈ shifts, ∑ l ∈ domain,
          ∑ i ∈ rows, (f i l r * conj (f i l s)).re := by
  classical
  let g (i : ι) (l : κ) := ∑ r ∈ shifts, f i l r
  have havg (i : ι) : ∑ l ∈ domain, g i l = (shifts.card:ℂ) * z i := by
    unfold g
    rw [Finset.sum_comm]
    calc
      _ = ∑ _ ∈ shifts, z i := Finset.sum_congr rfl (translated i)
      _ = _ := by simp
  have hscale : ∑ i ∈ rows, a i * ∑ l ∈ domain, g i l =
      (shifts.card:ℂ) * (∑ i ∈ rows, a i * z i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [havg]; ring
  have hg (i : ι) : ‖∑ l ∈ domain, g i l‖^2 ≤
      (domain.card : ℝ) * ∑ l ∈ domain, ‖g i l‖^2 := by
    simpa using sum_cauchy domain (fun _ : κ => (1:ℂ)) (g i)
  calc
    _ = ‖∑ i ∈ rows, a i * ∑ l ∈ domain, g i l‖^2 := by
      rw [hscale, norm_mul, mul_pow, Complex.norm_natCast]
    _ ≤ (∑ i ∈ rows, ‖a i‖^2) * ∑ i ∈ rows, ‖∑ l ∈ domain, g i l‖^2 := sum_cauchy .. 
    _ ≤ (∑ i ∈ rows, ‖a i‖^2) *
        (∑ i ∈ rows, (domain.card : ℝ) * ∑ l ∈ domain, ‖g i l‖^2) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hg i) (by positivity)
    _ = _ := by
      rw [← Finset.mul_sum, ← mul_assoc]
      congr 1
      simp only [g, complex_sq_sum]
      conv_lhs =>
        rw [Finset.sum_comm]
        enter [2, l]
        rw [Finset.sum_comm]
        enter [2, r]
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro r _
      rw [Finset.sum_comm]

/-- Extend a row by zero outside the short dyadic interval. -/
def extendShort (L : ℕ) (f : ℕ → ℕ → ℂ) (m l : ℕ) : ℂ :=
  if l ∈ Finset.Ico L (2*L) then f m l else 0

/-- The exact short-axis differencing bound, including the L+R−1 boundary
factor for the manuscript's left-closed, right-open intervals. -/
theorem differencing (M L R : ℕ) (hR : 1 ≤ R) (hRL : R ≤ L)
    (a : ℕ → ℂ) (f : ℕ → ℕ → ℂ) :
    (R:ℝ)^2 * ‖∑ m ∈ Finset.Ico M (2*M), a m * ∑ l ∈ Finset.Ico L (2*L), f m l‖^2 ≤
      ((∑ m ∈ Finset.Ico M (2*M), ‖a m‖^2) * (L+R-1:ℕ)) *
        ∑ r ∈ Finset.range R, ∑ s ∈ Finset.range R, ∑ l ∈ Finset.Ico (L+1-R) (2*L),
          ∑ m ∈ Finset.Ico M (2*M),
            (extendShort L f m (l+r) * conj (extendShort L f m (l+s))).re := by
  have hh (m r : ℕ) (hr : r ∈ Finset.range R) :
      ∑ l ∈ Finset.Ico (L+1-R) (2*L), extendShort L f m (l+r) =
        ∑ l ∈ Finset.Ico L (2*L), f m l := by
    rw [Finset.sum_Ico_add']
    simp only [extendShort, Finset.sum_ite_mem]
    have hsub : Finset.Ico L (2*L) ⊆ Finset.Ico (L+1-R+r) (2*L+r) := by
      apply Finset.Ico_subset_Ico
      · have := Finset.mem_range.mp hr; omega
      · omega
    rw [Finset.inter_eq_right.mpr hsub]
  have h := differencing_of_translates (Finset.Ico M (2*M))
    (Finset.Ico (L+1-R) (2*L)) (Finset.range R) a
    (fun m => ∑ l ∈ Finset.Ico L (2*L), f m l)
    (fun m l r => extendShort L f m (l+r)) hh
  simpa only [Finset.card_range, Nat.card_Ico, show 2*L-(L+1-R) = L+R-1 by omega] using h

/-- The exact phase and its complex conjugate account for the reciprocal
difference used in the one-dimensional exponential sum. -/
def phase (x : ℝ) : ℂ := Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I)

theorem phase_norm (x : ℝ) : ‖phase x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem phase_difference (x y : ℝ) : phase x * conj (phase y) = phase (x-y) := by
  unfold phase
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  push_cast
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  ring

theorem reciprocal_phase_difference {t m l r : ℝ} (hm : m ≠ 0) (hl : l ≠ 0)
    (hlr : l+r ≠ 0) :
    phase (t/(m*l)) * conj (phase (t/(m*(l+r)))) =
      phase ((t*r/(l*(l+r)))/m) := by
  rw [phase_difference]
  congr 1
  field_simp
  ring

def shortRow (t : ℝ) (b : ℕ → ℂ) (m l : ℕ) :=
  b l * phase (t/((m:ℝ)*l))

def innerSum (M : ℕ) (C : ℝ) := ∑ m ∈ Finset.Ico M (2*M), phase (C/m)

def lagMass (M L : ℕ) (t : ℝ) (d : ℕ) :=
  ∑ l ∈ Finset.Ico L (2*L-d), ‖innerSum M (t*d/((l:ℝ)*(l+d)))‖

private theorem row_correlation (M L : ℕ) (t : ℝ) (b : ℕ → ℂ)
    (hb : ∀ l ∈ Finset.Ico L (2*L), ‖b l‖ ≤ 1) (hM : 0 < M) (hL : 0 < L)
    (l d : ℕ) (hl : l ∈ Finset.Ico L (2*L-d)) :
    (∑ m ∈ Finset.Ico M (2*M),
      (shortRow t b m l * conj (shortRow t b m (l+d))).re) ≤
      ‖innerSum M (t*d/((l:ℝ)*(l+d)))‖ := by
  obtain ⟨hl₁,hl₂⟩ := Finset.mem_Ico.mp hl
  have hbl := hb l (Finset.mem_Ico.mpr ⟨hl₁, by omega⟩)
  have hbd := hb (l+d) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
  rw [← Complex.re_sum]
  have heq :
      (∑ m ∈ Finset.Ico M (2*M), shortRow t b m l * conj (shortRow t b m (l+d))) =
        (b l * conj (b (l+d))) * innerSum M (t*d/((l:ℝ)*(l+d))) := by
    unfold innerSum
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m hm
    have hm' : (m:ℝ) ≠ 0 := by exact_mod_cast (hM.trans_le (Finset.mem_Ico.mp hm).1).ne'
    have hl' : (l:ℝ) ≠ 0 := by exact_mod_cast (hL.trans_le hl₁).ne'
    have hld : (l:ℝ)+d ≠ 0 := by positivity
    simp only [shortRow, map_mul, Nat.cast_add]
    rw [← reciprocal_phase_difference hm' hl' hld]
    ring
  rw [heq]
  apply (Complex.re_le_norm _).trans
  rw [norm_mul, norm_mul, Complex.norm_conj]
  exact mul_le_of_le_one_left (norm_nonneg _) (mul_le_one₀ hbl (norm_nonneg _) hbd)

private def corr (M L R : ℕ) (t : ℝ) (b : ℕ → ℂ) (r s : ℕ) :=
  ∑ l ∈ Finset.Ico (L+1-R) (2*L), ∑ m ∈ Finset.Ico M (2*M),
    (extendShort L (shortRow t b) m (l+r) * conj (extendShort L (shortRow t b) m (l+s))).re

private theorem corr_comm (M L R : ℕ) (t : ℝ) (b : ℕ → ℂ) (r s : ℕ) :
    corr M L R t b r s = corr M L R t b s r := by
  unfold corr
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro m _
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private theorem corr_le_lag (M L R : ℕ) (t : ℝ) (b : ℕ → ℂ)
    (hb : ∀ l ∈ Finset.Ico L (2*L), ‖b l‖ ≤ 1) (hM : 0 < M) (hR : 0 < R) (hRL : R ≤ L)
    (r s : ℕ) (hrs : r ≤ s) (hs : s < R) :
    corr M L R t b r s ≤ lagMass M L t (s-r) := by
  let H (j : ℕ) := ∑ m ∈ Finset.Ico M (2*M),
    (extendShort L (shortRow t b) m j * conj (extendShort L (shortRow t b) m (j+(s-r)))).re
  have hh : corr M L R t b r s = ∑ j ∈ Finset.Ico L (2*L-(s-r)), H j := by
    unfold corr
    have hshift : ∀ l : ℕ, l+s = (l+r)+(s-r) := by omega
    simp_rw [hshift]
    change (∑ l ∈ Finset.Ico (L+1-R) (2*L), H (l+r)) = _
    rw [Finset.sum_Ico_add']
    symm
    apply Finset.sum_subset (Finset.Ico_subset_Ico (by omega) (by omega))
    intro j _ hnot
    unfold H
    apply Finset.sum_eq_zero
    intro m _
    by_cases h : j ∈ Finset.Ico L (2*L)
    · have hd : j+(s-r) ∉ Finset.Ico L (2*L) := by
        simp only [Finset.mem_Ico] at h hnot ⊢; omega
      simp [extendShort, hd]
    · simp [extendShort, h]
  rw [hh]
  unfold lagMass
  apply Finset.sum_le_sum
  intro l hl
  have hl' : l ∈ Finset.Ico L (2*L) := by
    simp only [Finset.mem_Ico] at hl ⊢; omega
  have hl'' : l+(s-r) ∈ Finset.Ico L (2*L) := by
    simp only [Finset.mem_Ico] at hl ⊢; omega
  simpa only [H, extendShort, if_pos hl', if_pos hl''] using
    row_correlation M L t b hb hM (hR.trans_le hRL) l (s-r) hl

private theorem sum_gaps (H : ℕ → ℝ) (hH : ∀ i, 0 ≤ H i) (R r : ℕ) (hr : r < R) :
    (∑ s ∈ Finset.range R, if s < r then H (r-s) else H (s-r)) ≤
      H 0 + 2 * ∑ d ∈ Finset.Ico 1 R, H d := by
  have hlow :
      ∑ s ∈ Finset.range r, (if s < r then H (r-s) else H (s-r)) ≤
        ∑ d ∈ Finset.Ico 1 R, H d := by
    calc
      _ = ∑ s ∈ Finset.Ico 0 r, H (r-s) := by
        rw [Nat.Ico_zero_eq_range]
        apply Finset.sum_congr rfl
        intro s hs
        simp [Finset.mem_range.mp hs]
      _ = ∑ d ∈ Finset.Ico 1 (r+1), H d := by
        rw [Finset.sum_Ico_reflect H 0 (by omega : r ≤ r+1)]; simp
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Ico_subset_Ico le_rfl (by omega)) (fun d _ _ => hH d)
  have hhigh :
      ∑ s ∈ Finset.Ico (r+1) R, (if s < r then H (r-s) else H (s-r)) ≤
        ∑ d ∈ Finset.Ico 1 R, H d := by
    calc
      _ = ∑ d ∈ Finset.Ico 1 (R-r), H d := by
        have h' : R-r+r = R := by omega
        rw [show r+1 = 1+r by omega, ← h', ← Finset.sum_Ico_add', Nat.add_sub_cancel]
        apply Finset.sum_congr rfl
        intro d _
        simp
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Ico_subset_Ico le_rfl (by omega)) (fun d _ _ => hH d)
  have heq := Finset.sum_range_add_sum_Ico (fun s => if s<r then H (r-s) else H (s-r))
    (show r+1 ≤ R by omega)
  rw [Finset.sum_range_succ] at heq
  simp only [lt_irrefl, ↓reduceIte, Nat.sub_self] at heq
  linarith

private theorem lag_zero (M L : ℕ) (t : ℝ) : lagMass M L t 0 = (L:ℝ)*M := by
  simp [lagMass, innerSum, phase, two_mul]

/-- The main differencing inequality before the second-derivative estimate.
The two correlations at l and l+d have become the actual sum of exp(2πi C/m)
along the long axis. No derivative or analytic estimate is assumed. -/
theorem rectangle_difference_bound {M L R : ℕ} (hM : 0 < M) (hR : 0 < R) (hRL : R ≤ L)
    (t : ℝ) (a b : ℕ → ℂ)
    (ha : ∀ m ∈ Finset.Ico M (2*M), ‖a m‖ ≤ 1)
    (hb : ∀ l ∈ Finset.Ico L (2*L), ‖b l‖ ≤ 1) :
    (R:ℝ)^2 * ‖∑ m ∈ Finset.Ico M (2*M), a m * ∑ l ∈ Finset.Ico L (2*L),
      shortRow t b m l‖^2 ≤
        (M:ℝ)*(L+R-1:ℕ)*R * ((L:ℝ)*M + 2*∑ d ∈ Finset.Ico 1 R, lagMass M L t d) := by
  have hmass d : 0 ≤ lagMass M L t d := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hbound (r : ℕ) (hr : r ∈ Finset.range R) :
      (∑ s ∈ Finset.range R, corr M L R t b r s) ≤
        (L:ℝ)*M + 2*∑ d ∈ Finset.Ico 1 R, lagMass M L t d := by
    rw [← lag_zero M L t]
    apply le_trans _ (sum_gaps _ hmass R r (Finset.mem_range.mp hr))
    apply Finset.sum_le_sum
    intro s hs
    split_ifs with hsr
    · rw [corr_comm]
      exact corr_le_lag M L R t b hb hM hR hRL s r hsr.le (Finset.mem_range.mp hr)
    · exact corr_le_lag M L R t b hb hM hR hRL r s (le_of_not_gt hsr) (Finset.mem_range.mp hs)
  have hrows : ∑ m ∈ Finset.Ico M (2*M), ‖a m‖^2 ≤ (M:ℝ) := by
    calc
      _ ≤ ∑ _ ∈ Finset.Ico M (2*M), (1:ℝ)^2 :=
        Finset.sum_le_sum fun m hm => pow_le_pow_left₀ (norm_nonneg _) (ha m hm) 2
      _ = _ := by simp [two_mul]
  have hc := Finset.sum_le_sum hbound
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hc
  have hpos : 0 ≤ (L:ℝ)*M + 2*∑ d ∈ Finset.Ico 1 R, lagMass M L t d := by
    have := Finset.sum_nonneg (s := Finset.Ico 1 R) (fun d _ => hmass d); positivity
  apply (differencing M L R hR hRL a (shortRow t b)).trans
  change (∑ m ∈ Finset.Ico M (2*M), ‖a m‖^2) * _ * (∑ r ∈ Finset.range R, ∑ s ∈ Finset.range R, corr M L R t b r s) ≤ _
  rw [mul_assoc ((M:ℝ)*(L+R-1:ℕ))]
  exact le_trans (mul_le_mul_of_nonneg_left hc (by positivity))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hrows (by positivity)) (by positivity))

private theorem reciprocal_second_difference {x C : ℝ} (hx : 0 < x) :
    (C/(x+1+1) - C/(x+1)) - (C/(x+1) - C/x) = 2*C/(x*(x+1)*(x+2)) := by
  have h₁ : x+1 ≠ 0 := by linarith
  have h₂ : x+2 ≠ 0 := by linarith
  rw [show x+1+1 = x+2 by ring]
  field_simp [hx.ne', h₁, h₂]
  ring

/-- A kernel-checked second-derivative test for the precise reciprocal phase.
It applies the upstream discrete test to the rational second difference
2C/[m(m+1)(m+2)], including the two integer endpoints. -/
theorem reciprocal_van_der_corput {M : ℕ} (hM : 0 < M) {C : ℝ} (hC : 0 < C) :
    ‖innerSum M C‖ ≤ 32*Real.sqrt (C/M) + 16*M/Real.sqrt (C/M) := by
  let lam := C / (4*(M:ℝ)^3)
  have hm : (0:ℝ) < M := by exact_mod_cast hM
  have hl : 0 < lam := by dsimp [lam]; positivity
  have hdiff (n : ℕ) (hn : M-1 < n) (hn' : n < 2*M-1) :
      lam ≤ ((C/(↑(n+1+1):ℝ) - C/(↑(n+1):ℝ)) - (C/(↑(n+1):ℝ) - C/n)) ∧
      ((C/(↑(n+1+1):ℝ) - C/(↑(n+1):ℝ)) - (C/(↑(n+1):ℝ) - C/n)) ≤ 8*lam := by
    have hmn : (M:ℝ) ≤ n := by exact_mod_cast (show M ≤ n by omega)
    have hn2 : (n:ℝ)+2 ≤ 2*M := by exact_mod_cast (show n+2 ≤ 2*M by omega)
    have hn0 := hm.trans_le hmn
    push_cast
    rw [reciprocal_second_difference hn0]
    have hmax : (n:ℝ)*((n:ℝ)+1)*((n:ℝ)+2) ≤ (2*M:ℝ)^3 := by
      calc
        _ ≤ (2*M:ℝ) * (2*M) * (2*M) := by gcongr <;> linarith
        _ = _ := by ring
    have hmin : (M:ℝ)^3 ≤ (n:ℝ)*(n+1)*(n+2) := by
      calc
        _ = (M:ℝ)*M*M := by ring
        _ ≤ _ := by gcongr <;> linarith
    constructor
    · unfold lam
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_left hmax hC.le]
    · unfold lam
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_left hmin hC.le]
  have h := Salt.ExpSum.vdC_second_derivative (f := fun n => C / (n:ℝ))
    (a := M-1) (b := 2*M-1) (c := 8) (by omega) hl (by norm_num)
    (fun n hn hn' => (hdiff n hn hn').1) (fun n hn hn' => (hdiff n hn hn').2)
  have hset : Finset.Ioc (M-1) (2*M-1) = Finset.Ico M (2*M) := by
    ext x; simp only [Finset.mem_Ioc, Finset.mem_Ico]; omega
  rw [hset] at h
  have hlen : (↑(2*M-1):ℝ) - (↑(M-1):ℝ) = M := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast; ring
  rw [hlen] at h
  let z := Real.sqrt (C/(M:ℝ))
  have hz : 0 < z := Real.sqrt_pos.mpr (div_pos hC hm)
  have hzsq : z^2 = C/M := Real.sq_sqrt (div_pos hC hm).le
  have hsq : (z/(2*(M:ℝ)))^2 = lam := by
    rw [div_pow, hzsq]; unfold lam; field_simp; ring
  have hsqrt : Real.sqrt lam = z/(2*(M:ℝ)) := by
    rw [← hsq, Real.sqrt_sq (by positivity)]
  change ‖innerSum M C‖ ≤ 8 * (8*(M:ℝ)*Real.sqrt lam + 1/Real.sqrt lam) at h
  apply h.trans
  rw [hsqrt]
  change 8*(8*(M:ℝ)*(z/(2*M))+1/(z/(2*M))) ≤ 32*z+16*M/z
  apply le_of_eq
  field_simp
  ring

/-- Bound the actual reciprocal-phase correlations on each positive lag.
The scale U satisfies U²=t/(M L²). -/
theorem lag_mass_bound {M L d : ℕ} {t U : ℝ} (hM : 0 < M) (hL : 0 < L)
    (hd : 0 < d) (hU : 0 < U) (ht : t = U^2*M*(L:ℝ)^2) :
    lagMass M L t d ≤ L*(32*(U*Real.sqrt d)+32*M/(U*Real.sqrt d)) := by
  have hm : (0:ℝ) < M := by exact_mod_cast hM
  have hl : (0:ℝ) < L := by exact_mod_cast hL
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have ht' : 0 < t := ht ▸ by positivity
  let V := U*Real.sqrt d
  have hV : 0 < V := by dsimp [V]; positivity
  have hVsq : V^2 = U^2*d := by dsimp [V]; rw [mul_pow, Real.sq_sqrt hd'.le]
  let J := Finset.Ico L (2*L-d)
  have hcoef : 0 ≤ 32*V+32*M/V := by positivity
  have hterm l (hll : l ∈ J) :
      ‖innerSum M (t*d/((l:ℝ)*(l+d)))‖ ≤ 32*V+32*M/V := by
    have ⟨lo,hi⟩ := Finset.mem_Ico.mp hll
    have h₁ : (L:ℝ) ≤ l := by exact_mod_cast lo
    have h₂ : (l:ℝ)+d ≤ 2*L := by exact_mod_cast (show l+d ≤ 2*L by omega)
    have h₃ : (0:ℝ) < l := hl.trans_le h₁
    let C := t*d/((l:ℝ)*(l+d))
    have hc : 0 < C := by dsimp [C]; positivity
    have hp₁ : (L:ℝ)^2 ≤ (l:ℝ)*(l+d) := by rw [sq]; gcongr; linarith
    have hp₂ : (l:ℝ)*(l+d) ≤ (2*L:ℝ)^2 := by rw [sq]; gcongr; linarith
    have zhi : Real.sqrt (C/M) ≤ V := by
      apply (Real.sqrt_le_left hV.le).mpr
      dsimp [C]
      rw [div_div, div_le_iff₀ (by positivity), hVsq, ht]
      have hmul := mul_le_mul_of_nonneg_left hp₁ (show 0 ≤ U^2*(d:ℝ)*M by positivity)
      linarith only [hmul]
    have zlo : V/2 ≤ Real.sqrt (C/M) := by
      apply Real.le_sqrt_of_sq_le
      dsimp [C]
      rw [div_div, le_div_iff₀ (by positivity), div_pow, hVsq, ht]
      have hmul := mul_le_mul_of_nonneg_left hp₂ (show 0 ≤ U^2*(d:ℝ)*M by positivity)
      linarith only [hmul]
    have hz : 0 < Real.sqrt (C/M) := by positivity
    have hinv : 16*(M:ℝ)/Real.sqrt (C/M) ≤ 32*M/V := by
      rw [div_le_div_iff₀ hz hV]
      linarith only [mul_le_mul_of_nonneg_left zlo hm.le]
    exact (reciprocal_van_der_corput hM hc).trans (by linarith)
  calc
    _ ≤ ∑ _ ∈ J, (32*V+32*M/V) := Finset.sum_le_sum hterm
    _ = (J.card:ℝ)*(32*V+32*M/V) := by simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hcoef
      exact_mod_cast (show J.card ≤ L by dsimp [J]; rw [Nat.card_Ico]; omega)

private theorem sqrt_step (x : ℝ) (hx : 0 ≤ x) :
    3*Real.sqrt x ≤ 2*((x+1)*Real.sqrt (x+1)-x*Real.sqrt x) := by
  let u := Real.sqrt (x+1)
  let v := Real.sqrt x
  have hu : u^2 = x+1 := Real.sq_sqrt (by linarith)
  have hv : v^2 = x := Real.sq_sqrt hx
  have huv : v ≤ u := Real.sqrt_le_sqrt (by linarith)
  have hp : 0 < u+v := by dsimp [u,v]; positivity
  change 3*v ≤ 2*((x+1)*u-x*v)
  apply le_of_mul_le_mul_right (a := u+v) _ hp
  rw [← hu, ← hv]
  have hone : (u-v)*(u+v)=1 := by nlinarith only [hu,hv]
  have haux : 0 ≤ (u-v)*(2*u+v) := mul_nonneg (sub_nonneg.mpr huv) (by dsimp [u,v]; positivity)
  calc
    _ ≤ 2*(u^2+u*v+v^2) := by nlinarith only [haux]
    _ = _ := by linear_combination -2*(u^2+u*v+v^2)*hone

private theorem sum_sqrt (R : ℕ) :
    (∑ d ∈ Finset.Ico 1 R, Real.sqrt (d:ℝ)) ≤ 2/3*(R:ℝ)*Real.sqrt R := by
  have hcut := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Ico_subset_Ico (by omega : 0 ≤ 1) (le_refl R))
    (fun d _ _ => Real.sqrt_nonneg (d:ℝ))
  rw [Nat.Ico_zero_eq_range] at hcut
  apply le_trans hcut
  let f (d : ℕ) := (d:ℝ)*Real.sqrt d
  have h : ∑ d ∈ Finset.range R, Real.sqrt d ≤ ∑ d ∈ Finset.range R, 2/3*(f (d+1)-f d) := by
    apply Finset.sum_le_sum
    intro d _
    have hh := sqrt_step (d:ℝ) (by positivity)
    dsimp [f]; push_cast; linarith
  rw [← Finset.mul_sum, Finset.sum_range_sub] at h
  simpa [f, mul_assoc] using h

private theorem inv_sqrt_step (x : ℝ) (hx : 0 ≤ x) :
    1/Real.sqrt (x+1) ≤ 2*(Real.sqrt (x+1)-Real.sqrt x) := by
  have hu : 0 < Real.sqrt (x+1) := Real.sqrt_pos.mpr (by linarith)
  have hv : Real.sqrt x ≤ Real.sqrt (x+1) := Real.sqrt_le_sqrt (by linarith)
  rw [div_le_iff₀ hu]
  nlinarith only [Real.sq_sqrt (show 0 ≤ x+1 by linarith), Real.sq_sqrt hx,
    sq_nonneg (Real.sqrt (x+1) - Real.sqrt x)]

private theorem sum_inv_sqrt (R : ℕ) :
    (∑ d ∈ Finset.Ico 1 R, 1/Real.sqrt (d:ℝ)) ≤ 2*Real.sqrt R := by
  cases R with
  | zero => simp
  | succ R =>
    rw [Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel]
    have h : (∑ d ∈ Finset.range R, 1 / Real.sqrt (↑(1+d):ℝ)) ≤
        ∑ d ∈ Finset.range R, (2*(Real.sqrt (↑(d+1):ℝ))-2*Real.sqrt (d:ℝ)) := by
      apply Finset.sum_le_sum
      intro d _
      push_cast
      rw [add_comm (1:ℝ) (d:ℝ)]
      simpa only [mul_sub] using inv_sqrt_step d (by positivity)
    rw [Finset.sum_range_sub (fun d : ℕ => 2*Real.sqrt (d:ℝ))] at h
    simp only [Nat.cast_zero, Real.sqrt_zero, mul_zero, sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ R))
       (by norm_num))

private theorem total_lags {M L R : ℕ} {t U : ℝ} (hM : 0 < M) (hL : 0 < L)
    (hU : 0 < U) (ht : t = U^2*M*(L:ℝ)^2) :
    (∑ d ∈ Finset.Ico 1 R, lagMass M L t d) ≤
      L*(32*U*(2/3*(R:ℝ)*Real.sqrt R) + 32*M/U*(2*Real.sqrt R)) := by
  let I := Finset.Ico 1 R
  calc
    _ ≤ ∑ d ∈ I, L*(32*(U*Real.sqrt d)+32*M/(U*Real.sqrt d)) :=
      Finset.sum_le_sum fun d hd => lag_mass_bound hM hL (Finset.mem_Ico.mp hd).1 hU ht
    _ = L*(32*U*(∑ d ∈ I, Real.sqrt (d:ℝ)) + 32*M/U*(∑ d ∈ I, 1/Real.sqrt (d:ℝ))) := by
      simp only [Finset.mul_sum, mul_add, Finset.sum_add_distrib]
      congr 1 <;> apply Finset.sum_congr rfl <;> intro d _ <;> ring
    _ ≤ _ := by
      gcongr
      · exact sum_sqrt _
      · exact sum_inv_sqrt _

/-- A nontrivial bound for the actual complex bilinear sum, with explicit
constants from the discrete second derivative test. Setting U² = t/(M L²)
makes its second and third terms homogeneous in the phase scale. -/
theorem exponential_rectangle {M L R : ℕ} {t U : ℝ}
    (hM : 0 < M) (hR : 0 < R) (hRL : R ≤ L)
    (hU : 0 < U) (ht : t = U^2*M*(L:ℝ)^2) (a b : ℕ → ℂ)
    (ha : ∀ m ∈ Finset.Ico M (2*M), ‖a m‖ ≤ 1)
    (hb : ∀ l ∈ Finset.Ico L (2*L), ‖b l‖ ≤ 1) :
    ‖∑ m ∈ Finset.Ico M (2*M), a m * ∑ l ∈ Finset.Ico L (2*L), shortRow t b m l‖^2 /
       ((M:ℝ)*L)^2 ≤ 2/(R:ℝ) + 86*U*Real.sqrt R/M + 256/(U*Real.sqrt R) := by
  have hL := hR.trans_le hRL
  have hm : (0:ℝ) < M := by exact_mod_cast hM
  have hl : (0:ℝ) < L := by exact_mod_cast hL
  have hr : (0:ℝ) < R := by exact_mod_cast hR
  have hz : 0 < Real.sqrt (R:ℝ) := Real.sqrt_pos.mpr hr
  have hs := rectangle_difference_bound hM hR hRL t a b ha hb
  have hsum := total_lags (R := R) hM hL hU ht
  have hh : (↑(L+R-1):ℝ) ≤ 2*(L:ℝ) := by exact_mod_cast (show L+R-1 ≤ 2*L by omega)
  have hbr : 0 ≤ (L:ℝ)*M + 2*∑ d ∈ Finset.Ico 1 R, lagMass M L t d := by
    have hx := Finset.sum_nonneg (s := Finset.Ico 1 R)
      (fun d _ => show 0 ≤ lagMass M L t d from Finset.sum_nonneg (fun _ _ => norm_nonneg _))
    positivity
  have hbig := hs.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hh hm.le) hr.le) hbr)
  have hupper := hbig.trans (mul_le_mul_of_nonneg_left (add_le_add_right
    (mul_le_mul_of_nonneg_left hsum (by norm_num : (0:ℝ) ≤ 2)) _) (by positivity))
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left (a := (R:ℝ)^2) _ (by positivity)
  apply hupper.trans
  have hzsq := Real.sq_sqrt hr.le
  let v := Real.sqrt (R:ℝ)
  change (M:ℝ)*(2*(L:ℝ))*R * ((L:ℝ)*M+2*((L:ℝ)*(32*U*(2/3*(R:ℝ)*v)+32*M/U*(2*v)))) ≤
    (R:ℝ)^2 * ((2/R +86*U*v/M+256/(U*v))*((M:ℝ)*L)^2)
  have hr' : (R:ℝ)=v^2 := hzsq.symm
  rw [hr']
  have hv : 0 < v := hz
  field_simp
  nlinarith only [show 0 ≤ (v^3*U^2) by positivity]

/-- Square-level control of all three costs in the nested rectangular bound.
Adding the squares before taking the square root absorbs the larger constants
in the discrete second-difference test. -/
private theorem scaled_costs {M L R U v D X e B : ℝ}
    (hm : 0 < M) (hl : 0 < L) (hr : 0 < R) (hU : 0 < U) (hv : 0 < v)
    (he : 0 < e) (hB : 0 < B) (hD : D = M*L) (hvR : v^2=R)
    (htop : U^2*B*L ≤ 2*X) (hbot : X ≤ 2*e*D*L*U^2)
    (rlo : D^2 ≤ 2*B^2*R) (rhi : R*B^2 ≤ D^2)
    (high : X*D^4*L ≤ B^7) (low : e*D^3*L ≤ X*B^2) :
    (2/R + 86*U*v/M + 256/(U*v))*D^2 ≤ 638*B^2 := by
  have hd : 0 < D := hD ▸ mul_pos hm hl
  have hdiag : 2/R*D^2 ≤ 4*B^2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hr]; linarith only [rlo]
  have hhi : (U*v*D*L)^2 ≤ 2*(B^2)^2 := by
    apply le_of_mul_le_mul_right (a := B^3) _ (by positivity)
    calc
      _ = (U^2*B*L)*(R*B^2)*(D^2*L) := by rw [← hvR]; ring
      _ ≤ 2*X*D^2*(D^2*L) := mul_le_mul_of_nonneg_right
        (mul_le_mul htop rhi (by positivity) (htop.trans' (by positivity))) (by positivity)
      _ = 2*(X*D^4*L) := by ring
      _ ≤ 2*B^7 := by linarith only [high]
      _ = _ := by ring
  have hh : 86*(U*v*D*L) ≤ 122*B^2 := by
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
    nlinarith only [hhi, sq_nonneg (B^2)]
  have hterm₂ : (86*U*v/M)*D^2 ≤ 122*B^2 := by
    have hfactor : 86*U*v/M*D^2 = 86*(U*v*D*L) := by rw [hD]; field_simp
    rwa [hfactor]
  have hmono : D^2 ≤ 2*U^2*B^2 := by
    apply le_of_mul_le_mul_left (a := e*D*L) _ (by positivity)
    calc
      _ = e*D^3*L := by ring
      _ ≤ X*B^2 := low
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hbot (show 0 ≤ B^2 by positivity)]
  have hlo : D^2 ≤ 2*(U*v)*B^2 := by
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
    calc
      _ = D^2*D^2 := by ring
      _ ≤ (2*U^2*B^2)*(2*B^2*R) := mul_le_mul hmono rlo (by positivity) (by positivity)
      _ = _ := by rw [← hvR]; ring
  have hterm₃ : 256/(U*v)*D^2 ≤ 512*B^2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith only [hlo]
  linarith only [hdiag,hterm₂,hterm₃]

/-- Uniform single-frequency bound in the squared rectangular region.
B is the target size, X the height, e the presieve modulus and h the
integer Fourier frequency. Only the explicit rectangular dimensions occur
in the hypotheses; the exponential sum itself is estimated from scratch. -/
theorem rectangle_amplitude {M L R h : ℕ} {x e B X : ℝ}
    (hM : 0 < M) (hR : 0 < R) (hRL : R ≤ L) (hh : 1 ≤ h) (he : 1 ≤ e)
    (hB : 0 < B) (hX : 0 < X) (hxlo : X/2 ≤ x) (hxhi : x ≤ 2*X)
    (hfreq : (h:ℝ)*B ≤ M*L)
    (rlo : ((M:ℝ)*L)^2 ≤ 2*B^2*R) (rhi : (R:ℝ)*B^2 ≤ ((M:ℝ)*L)^2)
    (high : X*((M:ℝ)*L)^4*L ≤ B^7) (low : e*((M:ℝ)*L)^3*L ≤ X*B^2)
    (a b : ℕ → ℂ) (ha : ∀ m ∈ Finset.Ico M (2*M), ‖a m‖ ≤ 1)
    (hb : ∀ l ∈ Finset.Ico L (2*L), ‖b l‖ ≤ 1) :
    ‖∑ m ∈ Finset.Ico M (2*M), a m * ∑ l ∈ Finset.Ico L (2*L),
        shortRow (h*x/e) b m l‖ ≤ 26*B := by
  let t : ℝ := h*x/e
  let D : ℝ := M*L
  let U := Real.sqrt (t/((M:ℝ)*(L:ℝ)^2))
  have hm : 0 < (M:ℝ) := by exact_mod_cast hM
  have hl : 0 < (L:ℝ) := by exact_mod_cast (hR.trans_le hRL)
  have hr : 0 < (R:ℝ) := by exact_mod_cast hR
  have he' : 0 < e := by linarith
  have hx : 0 < x := by linarith
  have hh' : (1:ℝ) ≤ h := by exact_mod_cast hh
  have htpos : 0 < t := by dsimp [t]; positivity
  have hU : 0 < U := by dsimp [U]; positivity
  have hD : 0 < D := mul_pos hm hl
  have hu : U^2*(M:ℝ)*(L:ℝ)^2 = t := by
    rw [mul_assoc, show U^2 = t/((M:ℝ)*(L:ℝ)^2) from Real.sq_sqrt (by positivity)]
    field_simp
  have hs := exponential_rectangle hM hR hRL hU hu.symm a b ha hb
  rw [div_le_iff₀ (by positivity)] at hs
  have htop : U^2*B*L ≤ 2*X := by
    apply le_of_mul_le_mul_right (a := D*e) _ (by positivity)
    have hte : t*e = h*x := by dsimp [t]; field_simp
    calc
      _ = (U^2*M*(L:ℝ)^2)*e*B := by dsimp [D]; ring
      _ = (h:ℝ)*B*x := by rw [hu,hte]; ring
      _ ≤ (M:ℝ)*L*(2*X) := mul_le_mul hfreq hxhi hx.le (by positivity)
      _ ≤ _ := by dsimp [D]; nlinarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ 2*X*(M:ℝ)*L by positivity)]
  have hbot : X ≤ 2*e*D*L*U^2 := by
    have hte : t*e = h*x := by dsimp [t]; field_simp
    rw [← hu] at hte
    dsimp [D]
    nlinarith only [hxlo,hte,mul_le_mul_of_nonneg_right hh' hx.le]
  have hc := scaled_costs hm hl hr hU (Real.sqrt_pos.mpr hr) he' hB (D := D) rfl
    (Real.sq_sqrt hr.le) htop hbot rlo rhi high low
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
  exact (hs.trans hc).trans (by nlinarith only [sq_nonneg B])

/-- The integer choice R = floor ((D/B)^2) in both rectangular arguments. -/
private theorem choose_lag {M L : ℕ} {B : ℝ} (hM : 0 < M) (hL : 0 < L)
    (hB : 0 < B) (hlarge : B < (M:ℝ)*L) (hbalance : ((M:ℝ)*L)*M ≤ B^2) :
    ∃ R : ℕ, 0 < R ∧ R ≤ L ∧ ((M:ℝ)*L)^2 ≤ 2*B^2*R ∧
      (R:ℝ)*B^2 ≤ ((M:ℝ)*L)^2 := by
  let D : ℝ := M*L
  let T := (D/B)^2
  have hm : 0 < (M:ℝ) := by exact_mod_cast hM
  have hl : 0 < (L:ℝ) := by exact_mod_cast hL
  have h1 : 1 ≤ D/B := (le_div_iff₀ hB).mpr (by simpa only [one_mul, D] using hlarge.le)
  have hT : 1 ≤ T := one_le_pow₀ h1
  have hT' : T*B^2 = D^2 := by dsimp [T]; rw [div_pow]; field_simp
  have hfloor := Nat.floor_le (show 0 ≤ T by linarith)
  have hpos := Nat.floor_pos.mpr hT
  have hr : (1:ℝ) ≤ ⌊T⌋₊ := by exact_mod_cast hpos
  refine ⟨⌊T⌋₊, hpos, Nat.floor_le_of_le ?_, ?_, ?_⟩
  · apply le_of_mul_le_mul_right (a := B^2) _ (by positivity)
    rw [hT']
    dsimp [D]
    nlinarith only [mul_le_mul_of_nonneg_right hbalance hl.le]
  · change D^2 ≤ _
    rw [← hT']
    have hf := Nat.lt_floor_add_one T
    have hbound : T ≤ 2*(⌊T⌋₊:ℝ) := by linarith
    linarith only [mul_le_mul_of_nonneg_right hbound (sq_nonneg B)]
  · change _ ≤ D^2
    rw [← hT']
    exact mul_le_mul_of_nonneg_right hfloor (sq_nonneg B)

/-- The exact exponents used in the two-ended nested sieve. -/
theorem nested_geometry {X e D P : ℝ} (hX : 1 ≤ X)
    (hD : 0 ≤ D) (hP : 0 ≤ P) (hshort : P^2 ≤ D)
    (hcap : D ≤ X^(0.55:ℝ))
    (hproduct : D*P ≤ X^(4*(2*(0.55-14/29))/3+0.55:ℝ))
    (hecap : e ≤ X^(0.009:ℝ)) :
    X*D^4*P ≤ (X^(14/29:ℝ))^7 ∧ e*D^3*P ≤ X*(X^(14/29:ℝ))^2 := by
  have hx : 0 < X := by linarith
  have hpow (v : ℝ) : 0 ≤ X^v := Real.rpow_nonneg hx.le v
  constructor
  · calc
      _ = X*(D^3*(D*P)) := by ring
      _ ≤ X*((X^(0.55:ℝ))^3 * X^(4*(2*(0.55-14/29))/3+0.55:ℝ)) := by gcongr
      _ = _ := by
        rw [← Real.rpow_mul_natCast hx.le, ← Real.rpow_add hx,
            ← Real.rpow_mul_natCast hx.le]
        nth_rw 1 [← Real.rpow_one X]
        rw [← Real.rpow_add hx]
        congr 1; norm_num
  · have hp : P ≤ X^(0.55/2:ℝ) := by
      apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (hpow _)
      rw [← Real.rpow_mul_natCast hx.le]
      norm_num
      rw [show (11/20:ℝ) = 0.55 by norm_num]; exact hshort.trans hcap
    calc
      _ ≤ X^(0.009:ℝ)*(X^(0.55:ℝ))^3 * X^(0.55/2:ℝ) := by gcongr
      _ ≤ _ := by
        rw [← Real.rpow_mul_natCast hx.le, ← Real.rpow_add hx, ← Real.rpow_add hx,
          ← Real.rpow_mul_natCast hx.le]
        nth_rw 2 [← Real.rpow_one X]
        rw [← Real.rpow_add hx]
        apply Real.rpow_le_rpow_of_exponent_le hX; norm_num

/-- Nontrivial branch of the nested tail, with all integer parameter choices
made internally and the paper's exponent 14/29. M denotes the long axis
after the optional interchange. No assumption about the exponential sum. -/
theorem nested_rectangle_amplitude {M L h : ℕ} {X e x : ℝ}
    (hM : L ≤ M) (hL : 0 < L) (hX : 1 ≤ X) (he : 1 ≤ e)
    (hecap : e ≤ X^(0.009:ℝ))
    (hlarge : X^(14/29:ℝ) < (M:ℝ)*L)
    (hbal : ((M:ℝ)*L)*M ≤ (X^(14/29:ℝ))^2)
    (hcap : (M:ℝ)*L ≤ X^(0.55:ℝ))
    (hprod : ((M:ℝ)*L)*L ≤ X^(4*(2*(0.55-14/29))/3+0.55:ℝ))
    (hh : 1 ≤ h) (hfreq : h ≤ ⌊((M:ℝ)*L)/(X^(14/29:ℝ))⌋₊)
    (hxlo : X/2 ≤ x) (hxhi : x ≤ 2*X)
    (a b : ℕ → ℂ) (ha : ∀ m ∈ Finset.Ico M (2*M), ‖a m‖ ≤ 1)
    (hb : ∀ l ∈ Finset.Ico L (2*L), ‖b l‖ ≤ 1) :
    ‖∑ m ∈ Finset.Ico M (2*M), a m * ∑ l ∈ Finset.Ico L (2*L),
        shortRow (h*x/e) b m l‖ ≤ 26*X^(14/29:ℝ) := by
  have hx : 0 < X := by linarith
  have hB := Real.rpow_pos_of_pos hx (14/29:ℝ)
  obtain ⟨R,hr,hrL,rlo,rhi⟩ := choose_lag (hL.trans_le hM) hL hB hlarge hbal
  have hshort : (L:ℝ)^2 ≤ (M:ℝ)*L := by
    rw [sq]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hM) (Nat.cast_nonneg _)
  obtain ⟨high,low⟩ := nested_geometry hX (by positivity) (by positivity)
    hshort hcap hprod hecap
  have hfr : (h:ℝ)*X^(14/29:ℝ) ≤ (M:ℝ)*L := by
    rw [← le_div_iff₀ hB]
    exact le_trans (by exact_mod_cast hfreq) (Nat.floor_le (by positivity))
  exact rectangle_amplitude (hL.trans_le hM) hr hrL hh he hB hx hxlo hxhi
    hfr rlo rhi high low a b ha hb

end
end LegendreP2.Bilinear
