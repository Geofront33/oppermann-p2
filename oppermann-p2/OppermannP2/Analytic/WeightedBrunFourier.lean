import OppermannP2.Analytic.WeightedBrunRectangle
import OppermannP2.Analytic.WeightedAxisNorms
import OppermannP2.Analytic.BrunModeEnvelope

/-! The weighted D7 discrepancy of the translated half tent. -/

namespace OppermannP2.WeightedBrunFourier

open Finset Real LegendreP2.TentFourier LegendreP2.Bilinear BrunRectangle BrunLag
open WeightedBrunLags BrunFourier WeightedAxisNorms
open scoped BigOperators

noncomputable section

/-- D7 needs the squared norms of the four actual separated coefficient
vectors on its two axes, and lag budgets in both directions. -/
theorem halfTent_rectangle_D7_shifted {n A T P R : ℕ} (hn : 1999 ≤ n)
    (hA : A = n^2 ∨ A = n*(n+1)) (hT : 0 < T) (hR : 0 < R) (hRP : R ≤ P)
    (M B : Finset ℕ) (w c : ℕ → ℝ)
    (mbox : M ⊆ Ico T (2*T)) (bbox : B ⊆ Ico P (2*P))
    {ρ τ α β ρLow τLow dilation factor growth : ℝ}
    (hρ : 0 ≤ ρ) (hτ : 0 ≤ τ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (lowRho : 0 ≤ ρLow) (lowTau : 0 ≤ τLow)
    (dilation_ge : 1 ≤ dilation) (factor_nn : 0 ≤ factor) (highFits : 1 ≤ factor*dilation)
    (growth_ge : 1 ≤ growth) (grows : Real.sqrt dilation ≤ growth^2)
    (lowFits : ρLow*τLow ≤ (factor/dilation)^2*(ρ*τ))
    (mlo : (∑ m ∈ M, lowSq T m * (w m)^2) ≤ τLow*T)
    (mhi : (∑ m ∈ M, highSq T m * (w m)^2) ≤ τ*T)
    (blo : (∑ d ∈ B, lowSq P d * (c d)^2) ≤ ρLow*P)
    (bhi : (∑ d ∈ B, highSq P d * (c d)^2) ≤ ρ*P)
    (hpos : ∀ u ∈ B, ∑ d ∈ forwardLags B R u, positiveWeight R d ≤ α*R)
    (hposBack : ∀ u ∈ B, ∑ d ∈ backwardLags B R u, positiveWeight R d ≤ α*R)
    (hneg : ∀ u ∈ B, ∑ d ∈ forwardLags B R u, negativeWeight R d ≤ β*Real.sqrt R)
    (hnegBack : ∀ u ∈ B, ∑ d ∈ backwardLags B R u, negativeWeight R d ≤ β*Real.sqrt R) :
    let S := Real.sqrt ((n:ℝ)^2 + 2*n)
    |halfTentRectangle n A M B w c| ≤
      (factor*growth) * (Real.sqrt (ρ*τ*(1+(R:ℝ)/P)) *
        Real.sqrt (halfTentClosedSquare S (((T:ℝ)*P)^2/R)
          (α*(T:ℝ)*P^2*Real.sqrt ((R:ℝ)/P)) (β*((T:ℝ)*P)^2*Real.sqrt ((P:ℝ)/R)))) := by
  intro S
  let r := halfRadius n
  let center := (A:ℝ)+r
  let phaseWindow := Set.Icc (A:ℝ) ((A:ℝ)+2*r)
  let aspect := (T:ℝ)*P/r
  let u := fun i : ℕ ↦ ((i+1:ℕ):ℝ)/aspect
  let shiftedAspect := dilation*aspect
  let shiftedU := fun i : ℕ ↦ ((i+1:ℕ):ℝ)/shiftedAspect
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
  have dilation_pos : 0 < dilation := zero_lt_one.trans_le dilation_ge
  have shifted_pos : 0 < shiftedAspect := mul_pos dilation_pos hAspect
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
  have mm (m : ℕ) (hm : m ∈ M) : 0 < m := hT.trans_le (mem_Ico.mp (mbox hm)).1
  have pp (p : ℕ) (hp : p ∈ B) : 0 < p := hP.trans_le (mem_Ico.mp (bbox hp)).1
  have low_norm (D : Finset ℕ) (g : ℕ → ℝ) (K : ℕ) :
      (∑ u ∈ D, ‖(g u:ℂ)*K/u‖^2) = ∑ u ∈ D, lowSq K u*(g u)^2 := by
    apply sum_congr rfl
    intro u hu
    simp only [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_natCast,
      lowSq,div_pow,mul_pow,sq_abs]
    ring
  have high_norm (D : Finset ℕ) (g : ℕ → ℝ) (K : ℕ) :
      (∑ u ∈ D, ‖(g u:ℂ)*u/(2*K)‖^2) = ∑ u ∈ D, highSq K u*(g u)^2 := by
    apply sum_congr rfl
    intro u hu
    simp only [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_natCast,
      Complex.norm_ofNat,highSq,div_pow,mul_pow,sq_abs]
    ring
  have major_nn (i) : 0 ≤ major i := by dsimp [major]; positivity
  have point (i : ℕ) {k : ℤ} (hk : k ≠ 0)
      (habs : |(k:ℝ)| = ((i+1:ℕ):ℝ)) {x : ℝ} (hx : x ∈ phaseWindow)
      {ρ' τ' rate : ℝ} (rho : 0 ≤ ρ') (tau : 0 ≤ τ') (rate_nn : 0 ≤ rate)
      (product : ρ'*τ' ≤ rate^2*(ρ*τ))
      (v z : ℕ → ℂ) (hv : (∑ m ∈ M, ‖v m‖^2) ≤ τ'*T) (hz : (∑ p ∈ B, ‖z p‖^2) ≤ ρ'*P) :
      ‖rectPhase M B v z k x‖ ≤ rate*major i := by
    have nonzero : (k:ℝ)*x ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hk) (x_pos hx).ne'
    have mode := WeightedBrunRectangle.frequency_bound hT hR hRP M B mbox bbox v z
      nonzero hα hβ rho tau hv hz hpos hposBack hneg hnegBack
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
    have scaled : ρ'*τ'*(1+(R:ℝ)/P) ≤ rate^2*D := by
      calc
        _ ≤ (rate^2*(ρ*τ))*(1+(R:ℝ)/P) := mul_le_mul_of_nonneg_right product (by positivity)
        _ = _ := by dsimp [D]; ring
    have square_nn : 0 ≤ halfTentMajorantSquare S a b e (u i) := by
      unfold halfTentMajorantSquare
      positivity
    calc
      _ ≤ Real.sqrt ((rate^2*D)*halfTentMajorantSquare S a b e (u i)) :=
        Real.le_sqrt_of_sq_le (mode.trans ((mul_le_mul_of_nonneg_left shape (by positivity)).trans
          (mul_le_mul_of_nonneg_right scaled square_nn)))
      _ = rate*major i := by
        rw [mul_assoc, Real.sqrt_mul (sq_nonneg rate), Real.sqrt_sq rate_nn, Real.sqrt_mul dn]
  have single (i : ℕ) {k : ℤ} (hk : k ≠ 0) (habs : |(k:ℝ)| = ((i+1:ℕ):ℝ)) :
      ‖f k‖ ≤ factor*(omega shiftedAspect (i+1:ℕ) * major i / 2) := by
    rw [← habs]
    apply combine_shifted_modes hr' ht' hp' (abs_ne_zero.mpr (Int.cast_ne_zero.mpr hk))
      (major_nn i) dilation_pos factor_nn highFits
    · apply low_mode_bound hr M B _ _ mm pp hk ht' hp'
      intro x hx
      exact point i hk habs (window_eq ▸ hx) lowRho lowTau (div_nonneg factor_nn dilation_pos.le)
        lowFits _ _
        (by simpa only [Complex.ofReal_natCast] using (low_norm M w T).le.trans mlo)
        (by simpa only [Complex.ofReal_natCast] using (low_norm B c P).le.trans blo)
    · rw [sq_abs]
      apply high_mode_bound M B _ _ ht' hp'
      intro x hx
      simpa only [one_mul] using (point i hk habs (window_eq ▸ hx) hρ hτ (by norm_num : 0 ≤ (1:ℝ))
        (by simp : ρ*τ ≤ (1:ℝ)^2*(ρ*τ)) _ _
        (by simpa only [Complex.ofReal_natCast] using (high_norm M w T).le.trans mhi)
        (by simpa only [Complex.ofReal_natCast] using (high_norm B c P).le.trans bhi))
  have zero : f 0 = 0 := by simp [f,rectMode,halfTentHighMode]
  have cells (i : ℕ) :
      ‖f (i+1:ℕ)‖ + ‖f (-(i+1:ℕ):ℤ)‖ ≤ factor*(omega shiftedAspect (i+1:ℕ)*major i) := by
    have plus := single i (k:=(i+1:ℕ)) (by positivity) (by
      simp only [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (i+1))])
    have minus := single i (k:=(-(i+1:ℕ):ℤ)) (by push_cast; omega) (by
      simp only [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (i+1))])
    linarith only [plus,minus]
  have budgets (N : ℕ) : (∑ i ∈ range N, factor*(omega shiftedAspect (i+1:ℕ)*major i)) ≤
      (factor*growth)*(Real.sqrt D * Real.sqrt (halfTentClosedSquare S a b e)) := by
    let cell i := omega shiftedAspect (i+1:ℕ) * Real.sqrt (halfTentMajorantSquare S a b e (shiftedU i))
    calc
      _ ≤ ∑ i ∈ range N, (factor*growth)*(Real.sqrt D*cell i) := by
        apply sum_le_sum
        intro i _
        have shifted_up : 0 < shiftedU i := by dsimp [shiftedU]; positivity
        have relation : u i=dilation*shiftedU i := by
          dsimp [u,shiftedU,shiftedAspect]
          field_simp
        have scaled := shifted_majorant hs an bn en shifted_up dilation_ge growth_ge grows
        rw [← relation] at scaled
        have omega_nn : 0 ≤ omega shiftedAspect (i+1:ℕ) := by unfold omega; positivity
        calc
          _ ≤ factor*(omega shiftedAspect (i+1:ℕ) *
              (Real.sqrt D*(growth*Real.sqrt (halfTentMajorantSquare S a b e (shiftedU i))))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left scaled (Real.sqrt_nonneg _)) omega_nn) factor_nn
          _ = _ := by dsimp [cell]; ring
      _ = (factor*growth)*(Real.sqrt D * ∑ i ∈ range N, cell i) := by simp only [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (halfTent_D7_frequency_budget hs an bn en shifted_pos (range N)) (Real.sqrt_nonneg _))
        (by positivity)
  have h := signed_sum_le (modes_sum (A:=A) hn2 M B w c mm pp) zero _ budgets cells
  rw [Complex.norm_real, Real.norm_eq_abs] at h
  exact h

theorem halfTent_rectangle_D7 {n A T P R : ℕ} (hn : 1999 ≤ n)
    (hA : A = n^2 ∨ A = n*(n+1)) (hT : 0 < T) (hR : 0 < R) (hRP : R ≤ P)
    (M B : Finset ℕ) (w c : ℕ → ℝ)
    (mbox : M ⊆ Ico T (2*T)) (bbox : B ⊆ Ico P (2*P))
    {ρ τ α β : ℝ} (hρ : 0 ≤ ρ) (hτ : 0 ≤ τ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (mlo : (∑ m ∈ M, lowSq T m * (w m)^2) ≤ τ*T)
    (mhi : (∑ m ∈ M, highSq T m * (w m)^2) ≤ τ*T)
    (blo : (∑ d ∈ B, lowSq P d * (c d)^2) ≤ ρ*P)
    (bhi : (∑ d ∈ B, highSq P d * (c d)^2) ≤ ρ*P)
    (hpos : ∀ u ∈ B, ∑ d ∈ forwardLags B R u, positiveWeight R d ≤ α*R)
    (hposBack : ∀ u ∈ B, ∑ d ∈ backwardLags B R u, positiveWeight R d ≤ α*R)
    (hneg : ∀ u ∈ B, ∑ d ∈ forwardLags B R u, negativeWeight R d ≤ β*Real.sqrt R)
    (hnegBack : ∀ u ∈ B, ∑ d ∈ backwardLags B R u, negativeWeight R d ≤ β*Real.sqrt R) :
    let S := Real.sqrt ((n:ℝ)^2 + 2*n)
    |halfTentRectangle n A M B w c| ≤
      Real.sqrt (ρ*τ*(1+(R:ℝ)/P)) *
        Real.sqrt (halfTentClosedSquare S (((T:ℝ)*P)^2/R)
          (α*(T:ℝ)*P^2*Real.sqrt ((R:ℝ)/P)) (β*((T:ℝ)*P)^2*Real.sqrt ((P:ℝ)/R))) := by
  simpa only [one_mul] using halfTent_rectangle_D7_shifted hn hA hT hR hRP M B w c mbox bbox
    hρ hτ hα hβ hρ hτ (by norm_num : (1:ℝ) ≤ 1) (by norm_num : (0:ℝ) ≤ 1)
    (by norm_num : (1:ℝ) ≤ 1*1) (by norm_num : (1:ℝ) ≤ 1)
    (by norm_num : Real.sqrt (1:ℝ) ≤ 1^2) (by simp : ρ*τ ≤ ((1:ℝ)/1)^2*(ρ*τ))
    mlo mhi blo bhi hpos hposBack hneg hnegBack

theorem halfTent_rectangle_D7_shifted_normalized {n A T P R : ℕ} (hn : 1999 ≤ n)
    (hA : A = n^2 ∨ A = n*(n+1)) (hT : 0 < T) (hR : 0 < R) (hRP : R ≤ P)
    (M B : Finset ℕ) (w c : ℕ → ℝ)
    (mbox : M ⊆ Ico T (2*T)) (bbox : B ⊆ Ico P (2*P))
    {ρ τ α β ρLow τLow dilation factor growth : ℝ}
    (hρ : 0 ≤ ρ) (hτ : 0 ≤ τ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (lowRho : 0 ≤ ρLow) (lowTau : 0 ≤ τLow)
    (dilation_ge : 1 ≤ dilation) (factor_nn : 0 ≤ factor) (highFits : 1 ≤ factor*dilation)
    (growth_ge : 1 ≤ growth) (grows : Real.sqrt dilation ≤ growth^2)
    (lowFits : ρLow*τLow ≤ (factor/dilation)^2*(ρ*τ))
    (mlo : (∑ m ∈ M, lowSq T m * (w m)^2) ≤ τLow*T)
    (mhi : (∑ m ∈ M, highSq T m * (w m)^2) ≤ τ*T)
    (blo : (∑ d ∈ B, lowSq P d * (c d)^2) ≤ ρLow*P)
    (bhi : (∑ d ∈ B, highSq P d * (c d)^2) ≤ ρ*P)
    (hpos : ∀ u ∈ B, ∑ d ∈ forwardLags B R u, positiveWeight R d ≤ α*R)
    (hposBack : ∀ u ∈ B, ∑ d ∈ backwardLags B R u, positiveWeight R d ≤ α*R)
    (hneg : ∀ u ∈ B, ∑ d ∈ forwardLags B R u, negativeWeight R d ≤ β*Real.sqrt R)
    (hnegBack : ∀ u ∈ B, ∑ d ∈ backwardLags B R u, negativeWeight R d ≤ β*Real.sqrt R) :
    let S := Real.sqrt ((n:ℝ)^2 + 2*n)
    |halfTentRectangle n A M B w c|/S ≤
      (factor*growth) * (Real.sqrt (ρ*τ*(1+(R:ℝ)/P)) *
        Real.sqrt ((2.55:ℝ)^2*(((T:ℝ)*P)^2/R)/S^2 +
          (9.72:ℝ)^2*(α*(T:ℝ)*P^2*Real.sqrt ((R:ℝ)/P))/(S*Real.sqrt S) +
          (26.20:ℝ)^2*(β*((T:ℝ)*P)^2*Real.sqrt ((P:ℝ)/R))/(S^2*Real.sqrt S))) := by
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
  have h := halfTent_rectangle_D7_shifted hn hA hT hR hRP M B w c mbox bbox hρ hτ hα hβ
    lowRho lowTau dilation_ge factor_nn highFits growth_ge grows lowFits
    mlo mhi blo bhi hpos hposBack hneg hnegBack
  have divided := div_le_div_of_nonneg_right h s.le
  change (|halfTentRectangle n A M B w c|/S) ≤
    ((factor*growth)*(Real.sqrt (ρ*τ*(1+(R:ℝ)/P))*Real.sqrt (halfTentClosedSquare S x y z)))/S at divided
  apply divided.trans_eq
  change _ = (factor*growth)*(Real.sqrt (ρ*τ*(1+(R:ℝ)/P)) *
    Real.sqrt ((2.55:ℝ)^2*x/S^2 + (9.72:ℝ)^2*y/(S*Real.sqrt S) + (26.20:ℝ)^2*z/(S^2*Real.sqrt S)))
  rw [← halfTentClosedSquare_div s, Real.sqrt_div closed, Real.sqrt_sq s.le, mul_div_assoc, mul_div_assoc]


theorem halfTent_rectangle_D7_normalized {n A T P R : ℕ} (hn : 1999 ≤ n)
    (hA : A = n^2 ∨ A = n*(n+1)) (hT : 0 < T) (hR : 0 < R) (hRP : R ≤ P)
    (M B : Finset ℕ) (w c : ℕ → ℝ)
    (mbox : M ⊆ Ico T (2*T)) (bbox : B ⊆ Ico P (2*P))
    {ρ τ α β : ℝ} (hρ : 0 ≤ ρ) (hτ : 0 ≤ τ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (mlo : (∑ m ∈ M, lowSq T m * (w m)^2) ≤ τ*T)
    (mhi : (∑ m ∈ M, highSq T m * (w m)^2) ≤ τ*T)
    (blo : (∑ d ∈ B, lowSq P d * (c d)^2) ≤ ρ*P)
    (bhi : (∑ d ∈ B, highSq P d * (c d)^2) ≤ ρ*P)
    (hpos : ∀ u ∈ B, ∑ d ∈ forwardLags B R u, positiveWeight R d ≤ α*R)
    (hposBack : ∀ u ∈ B, ∑ d ∈ backwardLags B R u, positiveWeight R d ≤ α*R)
    (hneg : ∀ u ∈ B, ∑ d ∈ forwardLags B R u, negativeWeight R d ≤ β*Real.sqrt R)
    (hnegBack : ∀ u ∈ B, ∑ d ∈ backwardLags B R u, negativeWeight R d ≤ β*Real.sqrt R) :
    let S := Real.sqrt ((n:ℝ)^2 + 2*n)
    |halfTentRectangle n A M B w c|/S ≤
      Real.sqrt (ρ*τ*(1+(R:ℝ)/P)) *
        Real.sqrt ((2.55:ℝ)^2*(((T:ℝ)*P)^2/R)/S^2 +
          (9.72:ℝ)^2*(α*(T:ℝ)*P^2*Real.sqrt ((R:ℝ)/P))/(S*Real.sqrt S) +
          (26.20:ℝ)^2*(β*((T:ℝ)*P)^2*Real.sqrt ((P:ℝ)/R))/(S^2*Real.sqrt S)) := by
  simpa only [one_mul] using halfTent_rectangle_D7_shifted_normalized hn hA hT hR hRP M B w c mbox bbox
    hρ hτ hα hβ hρ hτ (by norm_num : (1:ℝ) ≤ 1) (by norm_num : (0:ℝ) ≤ 1)
    (by norm_num : (1:ℝ) ≤ 1*1) (by norm_num : (1:ℝ) ≤ 1)
    (by norm_num : Real.sqrt (1:ℝ) ≤ 1^2) (by simp : ρ*τ ≤ ((1:ℝ)/1)^2*(ρ*τ))
    mlo mhi blo bhi hpos hposBack hneg hnegBack

#print axioms halfTent_rectangle_D7_shifted
#print axioms halfTent_rectangle_D7_shifted_normalized

end
end OppermannP2.WeightedBrunFourier
