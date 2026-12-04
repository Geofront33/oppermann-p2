import OppermannP2.Analytic.BrunRectangle
import OppermannP2.Analytic.HalfTentRectangle

/-! Weighted Fourier summation for the truncated D7 rectangle. -/

namespace OppermannP2.BrunFourier

open Finset Real LegendreP2.TentFourier LegendreP2.Bilinear BrunRectangle BrunLag
open scoped BigOperators

noncomputable section

/-- Cauchy--Schwarz applied to a nonnegative weight and a square-root
majorant, preserving the separate terms under the root. -/
theorem weighted_sqrt_sum_sq_le {ι : Type*} (I : Finset ι) (w s : ι → ℝ)
    (hw : ∀ k ∈ I, 0 ≤ w k) (hs : ∀ k ∈ I, 0 ≤ s k) :
    (∑ k ∈ I, w k * Real.sqrt (s k))^2 ≤ (∑ k ∈ I, w k) * ∑ k ∈ I, w k * s k := by
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul I hw (fun k hk ↦ mul_nonneg (hw k hk) (hs k hk))
  intro k hk
  rw [mul_pow, Real.sq_sqrt (hs k hk)]
  exact le_of_eq (by ring)

/-- A position-independent Fourier square envelope on a half tent. The
frequency argument `u` is `|k| r/(TP)`. -/
def halfTentMajorantSquare (S a b c u : ℝ) : ℝ :=
  a + 8*b*((3/2)*Real.sqrt S*Real.sqrt u) +
    (128/3:ℝ)*c*((Real.sqrt S)⁻¹*(Real.sqrt u)⁻¹)

/-- Closed squared radius-normalized Fourier bound. The positive constant
is the half-window coefficient in the numerical rectangle replay. -/
def halfTentClosedSquare (S a b c : ℝ) : ℝ :=
  (2.55:ℝ)^2*a + (9.72:ℝ)^2*b*Real.sqrt S + (26.20:ℝ)^2*c/Real.sqrt S

/-- The two half-moment scales uniformly control the actual phase positions
in either Oppermann window. -/
theorem halfTent_half_moment_scales {n A : ℕ} (hn : 1999 ≤ n)
    (hA : A = n^2 ∨ A = n*(n+1)) {u x : ℝ} (hu : 0 < u)
    (hlo : (A:ℝ) ≤ x) (hhi : x ≤ (A:ℝ) + 2*(halfRadius n:ℝ)) :
    let S := Real.sqrt ((n:ℝ)^2 + 2*n)
    let F := u*(x/(halfRadius n:ℝ))
    Real.sqrt F ≤ (3/2:ℝ)*Real.sqrt S*Real.sqrt u ∧
      (Real.sqrt F)⁻¹ ≤ (Real.sqrt S)⁻¹*(Real.sqrt u)⁻¹ := by
  intro S F
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hS : 0 < S := by dsimp [S]; positivity
  obtain ⟨low, high⟩ := halfRadius_phase_position hn hA hlo hhi
  have flow : u*S ≤ F := mul_le_mul_of_nonneg_left low hu.le
  have fhigh : F ≤ (200/99:ℝ)*S*u := by
    exact (mul_le_mul_of_nonneg_left high hu.le).trans_eq (by dsimp [S]; ring)
  constructor
  · have cap : Real.sqrt (200/99:ℝ) ≤ 3/2 :=
      (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    have step := Real.sqrt_le_sqrt fhigh
    rw [Real.sqrt_mul (show 0 ≤ (200/99:ℝ)*S by positivity), Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 200/99)] at step
    exact step.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cap (by positivity)) (by positivity))
  · calc
      (Real.sqrt F)⁻¹ ≤ (Real.sqrt (u*S))⁻¹ :=
        inv_anti₀ (by positivity) (Real.sqrt_le_sqrt flow)
      _ = _ := by rw [Real.sqrt_mul hu.le, mul_inv, mul_comm]

/-- The closed Fourier budget from moments `0, 1/2, -1/2` and the
actual half-window scale bound. It applies to every finite prefix. -/
theorem halfTent_D7_frequency_budget {S a b c aspect : ℝ}
    (hs : 0 < S) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hp : 0 < aspect)
    (I : Finset ℕ) :
    (∑ k ∈ I, omega aspect (k+1:ℕ) *
      Real.sqrt (halfTentMajorantSquare S a b c (((k+1:ℕ):ℝ)/aspect))) ≤
      Real.sqrt (halfTentClosedSquare S a b c) := by
  let w := fun k : ℕ ↦ omega aspect (k+1:ℕ)
  let u := fun k : ℕ ↦ ((k+1:ℕ):ℝ)/aspect
  let s := fun k : ℕ ↦ halfTentMajorantSquare S a b c (u k)
  let p := 8*b*((3/2)*Real.sqrt S)
  let q := (128/3:ℝ)*c*(Real.sqrt S)⁻¹
  have wn (k : ℕ) : 0 ≤ w k := by dsimp [w, omega]; positivity
  have up (k : ℕ) : 0 < u k := by dsimp [u]; positivity
  have sn (k : ℕ) : 0 ≤ s k := by dsimp [s, halfTentMajorantSquare]; positivity
  have pn : 0 ≤ p := by dsimp [p]; positivity
  have qn : 0 ≤ q := by dsimp [q]; positivity
  obtain ⟨b0,bpos,bneg⟩ := half_moments hp
  have partialSum (e : ℝ) (lo : -1 < e) (hi : e < 1) :
      (∑ k ∈ I, w k * (u k)^e) ≤ moment aspect e :=
    (moment_bound hp lo hi).1.sum_le_tsum I (fun k _ ↦ mul_nonneg (wn k) (Real.rpow_nonneg (up k).le _))
  have m0 : (∑ k ∈ I, w k) ≤ 2.55 := by simpa using (partialSum 0 (by norm_num) (by norm_num)).trans b0
  have mp : (∑ k ∈ I, w k * Real.sqrt (u k)) ≤ 3.05 := by
    simpa only [Real.sqrt_eq_rpow] using (partialSum (1/2) (by norm_num) (by norm_num)).trans bpos
  have mn : (∑ k ∈ I, w k * (Real.sqrt (u k))⁻¹) ≤ 4.256 := by
    have h := (partialSum (-1/2) (by norm_num) (by norm_num)).trans bneg
    have power (k : ℕ) : (u k)^(-1/2:ℝ) = (Real.sqrt (u k))⁻¹ := by
      rw [show (-1/2:ℝ) = -(1/2) by ring, Real.rpow_neg (up k).le, ← Real.sqrt_eq_rpow]
    simp_rw [power] at h
    exact h
  have expand (k : ℕ) :
      w k * s k = w k*a + (w k*Real.sqrt (u k))*p + (w k*(Real.sqrt (u k))⁻¹)*q := by
    dsimp [s,p,q,halfTentMajorantSquare]
    ring
  have mS : (∑ k ∈ I, w k*s k) ≤ 2.55*a+3.05*p+4.256*q := by
    simp_rw [expand, sum_add_distrib, ← sum_mul]
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right m0 ha) (mul_le_mul_of_nonneg_right mp pn))
      (mul_le_mul_of_nonneg_right mn qn)
  have hCS := weighted_sqrt_sum_sq_le I w s (fun k _ ↦ wn k) (fun k _ ↦ sn k)
  have hsq := hCS.trans (mul_le_mul m0 mS (sum_nonneg fun k _ ↦ mul_nonneg (wn k) (sn k)) (by norm_num))
  apply Real.le_sqrt_of_sq_le
  refine hsq.trans ?_
  have bn : 0 ≤ b*Real.sqrt S := by positivity
  have cn : 0 ≤ c/Real.sqrt S := by positivity
  calc
    _ = (2.55:ℝ)^2*a + (2.55*3.05*8*(3/2))*(b*Real.sqrt S) +
        (2.55*4.256*(128/3))*(c/Real.sqrt S) := by dsimp [p,q]; ring
    _ ≤ _ := by
      unfold halfTentClosedSquare
      have hpcoef : (2.55*3.05*8*(3/2):ℝ) ≤ (9.72:ℝ)^2 := by norm_num
      have hncoef : (2.55*4.256*(128/3):ℝ) ≤ (26.20:ℝ)^2 := by norm_num
      have bound := add_le_add (add_le_add
        (le_refl ((2.55:ℝ)^2*a)) (mul_le_mul_of_nonneg_right hpcoef bn))
        (mul_le_mul_of_nonneg_right hncoef cn)
      simpa only [mul_assoc, div_eq_mul_inv] using bound

/-- The D7 rectangle estimate on an actual half tent. The long axis has
density `τ`, the truncated axis has density `ρ`, and the lag budgets are
`αR` and `β√R`. -/
theorem halfTent_rectangle_D7 {n A T P R : ℕ} (hn : 1999 ≤ n)
    (hA : A = n^2 ∨ A = n*(n+1)) (hT : 0 < T) (hR : 0 < R) (hRP : R ≤ P)
    (M B : Finset ℕ) (w c : ℕ → ℝ)
    (mbox : M ⊆ Ico T (2*T)) (bbox : B ⊆ Ico P (2*P))
    (mw : ∀ m ∈ M, |w m| ≤ 1) (bc : ∀ d ∈ B, |c d| ≤ 1)
    {ρ τ α β : ℝ} (hρ : 0 ≤ ρ) (hτ : 0 ≤ τ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (mcount : (M.card:ℝ) ≤ τ*T) (bcount : (B.card:ℝ) ≤ ρ*P)
    (hpos : ∀ u ∈ B, ∑ d ∈ forwardLags B R u, positiveWeight R d ≤ α*R)
    (hneg : ∀ u ∈ B, ∑ d ∈ forwardLags B R u, negativeWeight R d ≤ β*Real.sqrt R) :
    let S := Real.sqrt ((n:ℝ)^2 + 2*n)
    |halfTentRectangle n A M B w c| ≤
      Real.sqrt (ρ*τ*(1+(R:ℝ)/P)) *
        Real.sqrt (halfTentClosedSquare S (((T:ℝ)*P)^2/R)
          (α*(T:ℝ)*P^2*Real.sqrt ((R:ℝ)/P)) (β*((T:ℝ)*P)^2*Real.sqrt ((P:ℝ)/R))) := by
  intro S
  let r := halfRadius n
  let center := (A:ℝ)+r
  let phaseWindow := Set.Icc (A:ℝ) ((A:ℝ)+2*r)
  let aspect := (T:ℝ)*P/r
  let u := fun i : ℕ ↦ ((i+1:ℕ):ℝ)/aspect
  let D := ρ*τ*(1+(R:ℝ)/P)
  let a := ((T:ℝ)*P)^2/R
  let b := α*(T:ℝ)*P^2*Real.sqrt ((R:ℝ)/P)
  let e := β*((T:ℝ)*P)^2*Real.sqrt ((P:ℝ)/R)
  let major i := Real.sqrt D * Real.sqrt (halfTentMajorantSquare S a b e (u i))
  let f := rectMode M B (fun p ↦ (w p:ℂ)) (fun d ↦ (c d:ℂ)) r center
  have hP := hR.trans_le hRP
  have hn2 : 2 ≤ n := by omega
  have hr : 0 < r := by dsimp [r,halfRadius]; omega
  have hr' : (0:ℝ)<r := Nat.cast_pos.mpr hr
  have ht' : (0:ℝ)<T := Nat.cast_pos.mpr hT
  have hp' : (0:ℝ)<P := Nat.cast_pos.mpr hP
  have hAspect : 0 < aspect := by dsimp [aspect]; positivity
  have hs : 0 < S := by
    have hn' : (0:ℝ)<n := Nat.cast_pos.mpr (by omega)
    dsimp [S]
    positivity
  have an : 0 ≤ a := by dsimp [a]; positivity
  have bn : 0 ≤ b := by dsimp [b]; positivity
  have en : 0 ≤ e := by dsimp [e]; positivity
  have dn : 0 ≤ D := by dsimp [D]; positivity
  have up (i : ℕ) : 0 < u i := by dsimp [u]; positivity
  have window_eq : Set.Icc (center-(r:ℝ)) (center+(r:ℝ)) = phaseWindow := by
    rw [show center-(r:ℝ)=A by dsimp [center]; ring,
      show center+(r:ℝ)=(A:ℝ)+2*r by dsimp [center]; ring]
  have x_pos {x : ℝ} (hx : x ∈ phaseWindow) : 0 < x := by
    have hnp : 0 < n := by omega
    have na : 0 < A := by rcases hA with rfl | rfl <;> positivity
    exact (Nat.cast_pos.mpr na).trans_le hx.1
  have axis (Q : Finset ℕ) (K : ℕ) (h : Q ⊆ Ico K (2*K)) (q : ℕ) (hq : q ∈ Q) :
      (K:ℝ) ≤ q ∧ (q:ℝ) ≤ 2*K := by
    obtain ⟨lo, hi⟩ := mem_Ico.mp (h hq)
    exact ⟨by exact_mod_cast lo, by exact_mod_cast hi.le⟩
  have mm (m : ℕ) (hm : m ∈ M) : 0 < m := hT.trans_le (mem_Ico.mp (mbox hm)).1
  have pp (p : ℕ) (hp : p ∈ B) : 0 < p := hP.trans_le (mem_Ico.mp (bbox hp)).1
  have wu := unitCoeffs w M ht' (axis M T mbox) mw
  have cu := unitCoeffs c B hp' (axis B P bbox) bc
  have major_nn (i) : 0 ≤ major i := by dsimp [major]; positivity
  have point (i : ℕ) {k : ℤ} (hk : k ≠ 0)
      (habs : |(k:ℝ)| = ((i+1:ℕ):ℝ)) {x : ℝ} (hx : x ∈ phaseWindow)
      (v z : ℕ → ℂ) (hv : ∀ m ∈ M, ‖v m‖ ≤ 1) (hz : ∀ p ∈ B, ‖z p‖ ≤ 1) :
      ‖rectPhase M B v z k x‖ ≤ major i := by
    have nonzero : (k:ℝ)*x ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hk) (x_pos hx).ne'
    have mode := truncated_reciprocal_rectangle_density hT hR hRP M B mbox bbox v z hv hz
      nonzero hα hβ hρ hτ mcount bcount hpos hneg
    have eq_phase : rectPhase M B v z k x =
        ∑ m ∈ M, v m * ∑ p ∈ B, shortRow ((k:ℝ)*x) z m p := by
      unfold rectPhase
      apply sum_congr rfl
      intro m _
      rw [mul_sum]
      apply sum_congr rfl
      intro p _
      simp only [shortRow, Nat.cast_mul, mul_div_assoc, mul_assoc]
    let F := (u i)*(x/r)
    have eq_freq : |(k:ℝ)*x|/((T:ℝ)*P) = F := by
      rw [abs_mul, abs_of_pos (x_pos hx), habs]
      dsimp [F,u,aspect]
      field_simp
    dsimp only at mode
    rw [← eq_phase,eq_freq] at mode
    have scales := halfTent_half_moment_scales hn hA (up i) hx.1 hx.2
    change Real.sqrt F ≤ (3/2:ℝ)*Real.sqrt S*Real.sqrt (u i) ∧
      (Real.sqrt F)⁻¹ ≤ (Real.sqrt S)⁻¹*(Real.sqrt (u i))⁻¹ at scales
    have positive := mul_le_mul_of_nonneg_left scales.1 (show 0 ≤ 8*b by positivity)
    have negative := mul_le_mul_of_nonneg_left scales.2 (show 0 ≤ (128/3:ℝ)*e by positivity)
    have shape :
        frequencySquare T P R α β F ≤ halfTentMajorantSquare S a b e (u i) := by
      calc
        _ = a + 8*b*Real.sqrt F + (128/3:ℝ)*e*(Real.sqrt F)⁻¹ := by
          dsimp [frequencySquare,a,b,e]
          ring
        _ ≤ _ := add_le_add (add_le_add le_rfl positive) negative
    calc
      _ ≤ Real.sqrt (D*halfTentMajorantSquare S a b e (u i)) :=
        Real.le_sqrt_of_sq_le (mode.trans (mul_le_mul_of_nonneg_left shape dn))
      _ = major i := Real.sqrt_mul dn _
  have single (i : ℕ) {k : ℤ} (hk : k ≠ 0) (habs : |(k:ℝ)| = ((i+1:ℕ):ℝ)) :
      ‖f k‖ ≤ omega aspect (i+1:ℕ) * major i / 2 := by
    rw [← habs]
    apply combine_modes hr' ht' hp' (abs_ne_zero.mpr (Int.cast_ne_zero.mpr hk)) (major_nn i)
    · apply low_mode_bound hr M B _ _ mm pp hk ht' hp'
      intro x hx
      exact point i hk habs (window_eq ▸ hx) _ _ wu.1 cu.1
    · rw [sq_abs]
      apply high_mode_bound M B _ _ ht' hp'
      intro x hx
      exact point i hk habs (window_eq ▸ hx) _ _ wu.2 cu.2
  have zero : f 0 = 0 := by simp [f,rectMode,halfTentHighMode]
  have cells (i : ℕ) :
      ‖f (i+1:ℕ)‖ + ‖f (-(i+1:ℕ):ℤ)‖ ≤ omega aspect (i+1:ℕ)*major i := by
    have plus := single i (k:=(i+1:ℕ)) (by positivity) (by
      simp only [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (i+1))])
    have minus := single i (k:=(-(i+1:ℕ):ℤ)) (by push_cast; omega) (by
      simp only [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (i+1))])
    linarith only [plus,minus]
  have budgets (N : ℕ) : (∑ i ∈ range N, omega aspect (i+1:ℕ)*major i) ≤
      Real.sqrt D * Real.sqrt (halfTentClosedSquare S a b e) := by
    have pull (i : ℕ) : omega aspect (i+1:ℕ)*major i =
        Real.sqrt D*(omega aspect (i+1:ℕ)*Real.sqrt (halfTentMajorantSquare S a b e (u i))) := by
      dsimp [major]
      ring
    simp_rw [pull, ← mul_sum]
    exact mul_le_mul_of_nonneg_left
      (halfTent_D7_frequency_budget hs an bn en hAspect (range N)) (Real.sqrt_nonneg _)
  have h := signed_sum_le (modes_sum (A:=A) hn2 M B w c mm pp) zero _ budgets cells
  rw [Complex.norm_real, Real.norm_eq_abs] at h
  exact h

/-- Convert the closed D7 envelope to the journal's units of `√X`. -/
theorem halfTentClosedSquare_div {S a b c : ℝ} (hS : 0 < S) :
    halfTentClosedSquare S a b c / S^2 =
      (2.55:ℝ)^2*a/S^2 + (9.72:ℝ)^2*b/(S*Real.sqrt S) +
        (26.20:ℝ)^2*c/(S^2*Real.sqrt S) := by
  have root : 0 < Real.sqrt S := Real.sqrt_pos.mpr hS
  have eq : (Real.sqrt S)^2 = S := Real.sq_sqrt hS.le
  unfold halfTentClosedSquare
  field_simp [hS.ne',root.ne']
  ring_nf
  rw [eq]
  <;> ring

/-- The actual half-tent rectangle in units of `√X`, with the audited
coefficients `2.55`, `9.72`, and `26.20` under the joint square root. -/
theorem halfTent_rectangle_D7_normalized {n A T P R : ℕ} (hn : 1999 ≤ n)
    (hA : A = n^2 ∨ A = n*(n+1)) (hT : 0 < T) (hR : 0 < R) (hRP : R ≤ P)
    (M B : Finset ℕ) (w c : ℕ → ℝ)
    (mbox : M ⊆ Ico T (2*T)) (bbox : B ⊆ Ico P (2*P))
    (mw : ∀ m ∈ M, |w m| ≤ 1) (bc : ∀ d ∈ B, |c d| ≤ 1)
    {ρ τ α β : ℝ} (hρ : 0 ≤ ρ) (hτ : 0 ≤ τ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (mcount : (M.card:ℝ) ≤ τ*T) (bcount : (B.card:ℝ) ≤ ρ*P)
    (hpos : ∀ u ∈ B, ∑ d ∈ forwardLags B R u, positiveWeight R d ≤ α*R)
    (hneg : ∀ u ∈ B, ∑ d ∈ forwardLags B R u, negativeWeight R d ≤ β*Real.sqrt R) :
    let S := Real.sqrt ((n:ℝ)^2 + 2*n)
    |halfTentRectangle n A M B w c|/S ≤
      Real.sqrt (ρ*τ*(1+(R:ℝ)/P)) *
        Real.sqrt ((2.55:ℝ)^2*(((T:ℝ)*P)^2/R)/S^2 +
          (9.72:ℝ)^2*(α*(T:ℝ)*P^2*Real.sqrt ((R:ℝ)/P))/(S*Real.sqrt S) +
          (26.20:ℝ)^2*(β*((T:ℝ)*P)^2*Real.sqrt ((P:ℝ)/R))/(S^2*Real.sqrt S)) := by
  intro S
  let x := ((T:ℝ)*P)^2/R
  let y := α*(T:ℝ)*P^2*Real.sqrt ((R:ℝ)/P)
  let z := β*((T:ℝ)*P)^2*Real.sqrt ((P:ℝ)/R)
  have s : 0 < S := by
    have hn' : (0:ℝ)<n := Nat.cast_pos.mpr (by omega)
    dsimp [S]
    positivity
  have closed : 0 ≤ halfTentClosedSquare S x y z := by
    dsimp [halfTentClosedSquare,x,y,z]
    positivity
  have h := halfTent_rectangle_D7 hn hA hT hR hRP M B w c mbox bbox mw bc hρ hτ hα hβ
    mcount bcount hpos hneg
  have divided := div_le_div_of_nonneg_right h s.le
  change (|halfTentRectangle n A M B w c|/S) ≤
    (Real.sqrt (ρ*τ*(1+(R:ℝ)/P))*Real.sqrt (halfTentClosedSquare S x y z))/S at divided
  apply divided.trans_eq
  change _ = Real.sqrt (ρ*τ*(1+(R:ℝ)/P)) *
    Real.sqrt ((2.55:ℝ)^2*x/S^2 + (9.72:ℝ)^2*y/(S*Real.sqrt S) + (26.20:ℝ)^2*z/(S^2*Real.sqrt S))
  rw [← halfTentClosedSquare_div s, Real.sqrt_div closed, Real.sqrt_sq s.le, mul_div_assoc]

end

end OppermannP2.BrunFourier
