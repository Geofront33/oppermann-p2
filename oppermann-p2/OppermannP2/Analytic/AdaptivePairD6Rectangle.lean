import OppermannP2.Analytic.AdaptivePairD6Factors
import OppermannP2.Analytic.AdaptivePairPrimeMoments
import OppermannP2.Analytic.BrunBudget

/-! The numerical location factors hold on the actual half-tent rectangle. -/

namespace OppermannP2.AdaptivePairD6Rectangle

open Finset Real LegendreP2.Bilinear
open WeightedAxisNorms (lowSq highSq)
open AdaptivePairPrimeMoments
open LegendreP2.DyadicPrimeMass (Theta4)

noncomputable section

def fourierWeight (high : Bool) (L x : ℝ) : ℝ :=
  if high then x/(2*L) else L/x

def coeff (high : Bool) (L : ℕ) (w : ℕ → ℝ) (x : ℕ) : ℂ :=
  (w x*fourierWeight high L x : ℝ)

theorem low_eq (L : ℕ) (w : ℕ → ℝ) :
    coeff false L w = (fun x => (w x:ℂ)*L/x) := by
  funext x
  simp [coeff, fourierWeight]
  ring

theorem high_eq (L : ℕ) (w : ℕ → ℝ) :
    coeff true L w = (fun x => (w x:ℂ)*x/(2*L)) := by
  funext x
  simp [coeff, fourierWeight]
  ring

theorem coeff_norm_sq (b : Bool) (L : ℕ) (w : ℕ → ℝ) (x : ℕ) :
    ‖coeff b L w x‖^2 = (fourierWeight b L x)^2*(w x)^2 := by
  rw [coeff, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  ring

theorem abs_coeff_le_one {b : Bool} {L x : ℕ} (pos : 0 < L)
    (range : x ∈ Ico L (2*L)) {w : ℕ → ℝ} (bound : |w x| ≤ 1) :
    ‖coeff b L w x‖ ≤ 1 := by
  have lx : (L:ℝ) ≤ x := Nat.cast_le.mpr (mem_Ico.mp range).1
  have xr : (x:ℝ) ≤ 2*(L:ℝ) := by exact_mod_cast (mem_Ico.mp range).2.le
  have lp : 0 < (L:ℝ) := Nat.cast_pos.mpr pos
  have xp : 0 < (x:ℝ) := lp.trans_le lx
  have wBound : 0 ≤ fourierWeight b L x ∧ fourierWeight b L x ≤ 1 := by
    cases b
    · exact ⟨div_nonneg lp.le xp.le,(div_le_one xp).mpr lx⟩
    · exact ⟨by unfold fourierWeight; simp; positivity,(div_le_one (by positivity)).mpr xr⟩
  unfold coeff
  rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg wBound.1]
  simpa using mul_le_mul bound wBound.2 wBound.1 zero_le_one

abbrev density (p : ℕ) : ℝ := 1.001/(0.69*(p:ℝ))

theorem population (theta : Theta4) {p : ℕ} (lo : 47 ≤ p) {B : Finset ℕ}
    (box : B ⊆ Ico (2^p) (2*2^p)) (prime : ∀ x ∈ B,x.Prime) :
    (B.card:ℝ) ≤ density p*((2^p:ℕ):ℝ) := by
  have sub : B ⊆ ((Ico (2^p) (2*2^p)).filter Nat.Prime) := fun x h =>
    mem_filter.mpr ⟨box h,prime x h⟩
  have bound := OppermannP2.dyadic_prime_density theta (show 40 ≤ p by omega)
  exact (Nat.cast_le.mpr (card_le_card sub)).trans (by simpa [density] using bound)

private theorem primeCoefficients (theta : Theta4) {p : ℕ} (lo : 47 ≤ p) {B : Finset ℕ}
    (box : B ⊆ Ico (2^p) (2*2^p)) (prime : ∀ x ∈ B,x.Prime) (high : Bool) :
    let P := (2:ℕ)^p
    let b := coeff high P (fun _ => 1)
    (∑ x ∈ B, ‖b x‖^2) ≤ (0.59*density p)*(P:ℝ) ∧
    (∑ x ∈ B, (AdaptivePairReciprocal.positiveCoeff P b x)^2) ≤ (0.377*density p)*(P:ℝ) ∧
    (∑ x ∈ B, (AdaptivePairReciprocal.negativeCoeff P b x)^2) ≤ (0.470*density p)*(P:ℝ) := by
  intro P b
  obtain ⟨loD,upD,_⟩ := WeightedAxisNorms.prime_norms theta lo box prime
  obtain ⟨loP,upP,loN,upN⟩ := phase_norms theta lo box prime
  have pp : 0 < (P:ℝ) := by dsimp [P]; positivity
  have xp (x : ℕ) (hx : x ∈ B) : 0 < (x:ℝ) :=
    pp.trans_le (Nat.cast_le.mpr (mem_Ico.mp (box hx)).1)
  have raw (x : ℕ) : ‖b x‖^2 = (fourierWeight high P x)^2 := by
    simp only [b,coeff_norm_sq,one_pow,mul_one]
  have pEq (x : ℕ) (hx : x ∈ B) :
      (AdaptivePairReciprocal.positiveCoeff P b x)^2 =
        if high then highPositive P x else lowPositive P x := by
    rw [AdaptivePairReciprocal.positiveCoeff,mul_pow,raw,sq_sqrt (by have := xp x hx; positivity)]
    cases high <;> simp only [fourierWeight,ite_true,ite_false,highPositive,lowPositive,Bool.false_eq_true]
    all_goals field_simp
    all_goals ring
  have nEq (x : ℕ) (hx : x ∈ B) :
      (AdaptivePairReciprocal.negativeCoeff P b x)^2 =
        if high then highNegative P x else lowNegative P x := by
    rw [AdaptivePairReciprocal.negativeCoeff,mul_pow,raw,sq_sqrt (by positivity)]
    cases high <;> simp only [fourierWeight,ite_true,ite_false,highNegative,lowNegative,Bool.false_eq_true]
    all_goals field_simp
    all_goals ring
  simp_rw [raw]
  rw [sum_congr rfl pEq,sum_congr rfl nEq]
  cases high
  · exact ⟨by simpa [fourierWeight,lowSq,density,P] using loD,
      by simpa [density,P] using loP, by simpa [density,P] using loN⟩
  · exact ⟨by simpa [fourierWeight,highSq,density,P] using upD,
      by simpa [density,P] using upP, by simpa [density,P] using upN⟩

/-- The refined D6 bound in the orientation that expands the smaller
prime axis. A weighted norm bound on the other axis is sufficient. -/
theorem prime_expanded (theta : Theta4) {n A p s : ℕ} (hn : 1999 ≤ n)
    (hA : A=n^2 ∨ A=n*(n+1)) (plo : 47 ≤ p) (B D : Finset ℕ)
    (bBox : B ⊆ Ico (2^p) (2*2^p)) (dBox : D ⊆ Ico (2^s) (2*2^s))
    (prime : ∀ x ∈ B,x.Prime) (w : ℕ → ℝ) {τ : ℝ} (ht : 0 ≤ τ)
    (normD : ∀ high : Bool,
      (∑ u ∈ D, ‖coeff high (2^s) w u‖^2) ≤ τ*((2^s:ℕ):ℝ)) :
    let P : ℝ := (2:ℝ)^p
    let T : ℝ := (2:ℝ)^s
    let ρ := density p
    let S := sqrt ((n:ℝ)^2+2*n)
    |halfTentRectangle n A D B w (fun _ => 1)| ≤
      2.55*(0.77*sqrt (ρ*τ)*(P*T/sqrt P)) +
      6.60*(0.62*sqrt (ρ*τ)*(sqrt ρ*P*sqrt T))*sqrt (sqrt S) +
      27.82*(0.71*sqrt (ρ*τ)*(ρ^(1/4:ℝ)*P*T))/sqrt (sqrt S) := by
  intro P T ρ S
  have pp : 0 < (2:ℕ)^p := by positivity
  have tp : 0 < (2:ℕ)^s := by positivity
  have rp : 0 ≤ ρ := by dsimp [ρ,density]; positivity
  have casts : (((2^p:ℕ):ℝ)) = P ∧ (((2^s:ℕ):ℝ)) = T := by simp [P,T]
  have modes (high : Bool) {k : ℤ} {y : ℝ} (hk : k ≠ 0) (hy : 0 < y) :
      let F := |(k:ℝ)| * y/(T*P)
      ‖rectPhase D B (coeff high (2^s) w) (coeff high (2^p) (fun _ => 1)) k y‖ ≤
        0.77*sqrt (ρ*τ)*(P*T/sqrt P) +
        2*(0.62*sqrt (ρ*τ)*(sqrt ρ*P*sqrt T))*sqrt (sqrt F) +
        sqrt (512/9:ℝ)*(0.71*sqrt (ρ*τ)*(ρ^(1/4:ℝ)*P*T))/sqrt (sqrt F) := by
    intro F
    have nonzero : (k:ℝ)*y ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hk) hy.ne'
    obtain ⟨diag,pos,neg⟩ := primeCoefficients theta plo bBox prime high
    have raw := AdaptivePairD6Factors.prime_mode tp pp D B dBox bBox
      (coeff high (2^s) w) (coeff high (2^p) (fun _ => 1))
      nonzero rp ht (population theta plo bBox prime) (normD high) diag pos neg
    have eq : rectPhase D B (coeff high (2^s) w) (coeff high (2^p) (fun _ => 1)) k y =
        ∑ u ∈ D, coeff high (2^s) w u * ∑ v ∈ B,
          shortRow ((k:ℝ)*y) (coeff high (2^p) (fun _ => 1)) u v := by
      unfold rectPhase
      apply sum_congr rfl
      intro u _
      rw [mul_sum]
      apply sum_congr rfl
      intro v _
      simp only [shortRow,Nat.cast_mul,mul_div_assoc,mul_assoc]
    dsimp only at raw
    rw [← eq,abs_mul,abs_of_pos hy,casts.1,casts.2] at raw
    refine raw.trans_eq ?_
    change _ = _
    ring
  apply AdaptivePairFourier.of_modes hn hA tp pp D B w (fun _ => 1) dBox bBox
    (by positivity) (by positivity) (by positivity)
  intro k y hk hy
  constructor
  · simpa only [low_eq, casts.1, casts.2] using modes false hk hy
  · simpa only [high_eq, casts.1, casts.2] using modes true hk hy

/-- When the product axis is expanded, all three constants are multiplied
by the square root of the smaller prime's squared coefficient norm. -/
theorem product_expanded (theta : Theta4) {n A p s : ℕ} (hn : 1999 ≤ n)
    (hA : A=n^2 ∨ A=n*(n+1)) (plo : 47 ≤ p) (B D : Finset ℕ)
    (bBox : B ⊆ Ico (2^p) (2*2^p)) (dBox : D ⊆ Ico (2^s) (2*2^s))
    (prime : ∀ x ∈ B,x.Prime) (w : ℕ → ℝ) (hw : ∀ x ∈ D, |w x| ≤ 1) {τ : ℝ} (ht : 0 ≤ τ)
    (pop : (D.card:ℝ) ≤ τ*((2^s:ℕ):ℝ)) :
    let P : ℝ := (2:ℝ)^p
    let T : ℝ := (2:ℝ)^s
    let ρ := density p
    let S := sqrt ((n:ℝ)^2+2*n)
    |halfTentRectangle n A B D (fun _ => 1) w| ≤
      2.55*(0.77*sqrt (τ*ρ)*(T*P/sqrt T)) +
      6.60*(0.77*sqrt (τ*ρ)*(sqrt τ*T*sqrt P))*sqrt (sqrt S) +
      27.82*(0.77*sqrt (τ*ρ)*(τ^(1/4:ℝ)*T*P))/sqrt (sqrt S) := by
  intro P T ρ S
  have pp : 0 < (2:ℕ)^p := by positivity
  have tp : 0 < (2:ℕ)^s := by positivity
  have rp : 0 ≤ ρ := by dsimp [ρ,density]; positivity
  have casts : (((2^p:ℕ):ℝ)) = P ∧ (((2^s:ℕ):ℝ)) = T := by simp [P,T]
  have modes (high : Bool) {k : ℤ} {y : ℝ} (hk : k ≠ 0) (hy : 0 < y) :
      let F := |(k:ℝ)| * y/(P*T)
      ‖rectPhase B D (coeff high (2^p) (fun _ => 1)) (coeff high (2^s) w) k y‖ ≤
        0.77*sqrt (τ*ρ)*(T*P/sqrt T) +
        2*(0.77*sqrt (τ*ρ)*(sqrt τ*T*sqrt P))*sqrt (sqrt F) +
        sqrt (512/9:ℝ)*(0.77*sqrt (τ*ρ)*(τ^(1/4:ℝ)*T*P))/sqrt (sqrt F) := by
    intro F
    have nonzero : (k:ℝ)*y ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hk) hy.ne'
    have diag := (primeCoefficients theta plo bBox prime high).1
    have raw := AdaptivePairD6Factors.product_mode pp tp B D bBox dBox
      (coeff high (2^p) (fun _ => 1)) (coeff high (2^s) w)
      nonzero ht rp (fun d hd => abs_coeff_le_one tp (dBox hd) (hw d hd)) pop diag
    have eq : rectPhase B D (coeff high (2^p) (fun _ => 1)) (coeff high (2^s) w) k y =
        ∑ u ∈ B, coeff high (2^p) (fun _ => 1) u * ∑ v ∈ D,
          shortRow ((k:ℝ)*y) (coeff high (2^s) w) u v := by
      unfold rectPhase
      apply sum_congr rfl
      intro u _
      rw [mul_sum]
      apply sum_congr rfl
      intro v _
      simp only [shortRow,Nat.cast_mul,mul_div_assoc,mul_assoc]
    dsimp only at raw
    rw [← eq,abs_mul,abs_of_pos hy,casts.1,casts.2] at raw
    exact raw.trans_eq (by ring)
  apply AdaptivePairFourier.of_modes hn hA pp tp B D (fun _ => 1) w bBox dBox
    (by positivity) (by positivity) (by positivity)
  intro k y hk hy
  constructor
  · simpa only [low_eq, casts.1, casts.2] using modes false hk hy
  · simpa only [high_eq, casts.1, casts.2] using modes true hk hy

end

end OppermannP2.AdaptivePairD6Rectangle
