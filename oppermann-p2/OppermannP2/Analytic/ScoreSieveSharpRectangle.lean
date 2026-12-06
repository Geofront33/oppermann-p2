import OppermannP2.Analytic.ScoreSieveScaledFourier
import OppermannP2.Analytic.BrunFourier

/-! The truncated D7 rectangle already retains the tapered lag weights.
Its axis density and Fourier moments also apply to the odd score sieve,
with an arbitrary radius and common modulus fold. -/

namespace OppermannP2.ScoreSieveOddTent

open Finset Real LegendreP2.Bilinear LegendreP2.TentFourier
open BrunRectangle BrunFourier

noncomputable section

private theorem phase_square_D7 {T P R : ℕ} (tp : 0 < T) (rp : 0 < R) (leP : R ≤ P)
    (I J : Finset ℕ) (a b : ℕ → ℂ)
    (iBox : I ⊆ Ico T (2*T)) (jBox : J ⊆ Ico P (2*P))
    (aNorm : ∀ m ∈ I, ‖a m‖ ≤ 1) (bNorm : ∀ n ∈ J, ‖b n‖ ≤ 1)
    {k : ℤ} {x ρ τ : ℝ} (phasePos : (k:ℝ)*x ≠ 0)
    (nonnegρ : 0 ≤ ρ) (nonnegτ : 0 ≤ τ)
    (iDensity : (I.card:ℝ) ≤ τ*T) (jDensity : (J.card:ℝ) ≤ ρ*P) :
    ‖rectPhase I J a b k x‖^2 ≤ (ρ*τ*(1+(R:ℝ)/P)) *
      frequencySquare T P R (4/15) (4/3) (|(k:ℝ)*x|/((T:ℝ)*P)) := by
  have phaseEq : rectPhase I J a b k x =
      ∑ m ∈ I, a m * ∑ n ∈ J, shortRow ((k:ℝ)*x) b m n := by
    unfold rectPhase
    apply sum_congr rfl
    intro m _
    rw [mul_sum]
    apply sum_congr rfl
    intro n _
    simp only [shortRow,Nat.cast_mul,mul_div_assoc,mul_assoc]
  rw [phaseEq]
  exact truncated_reciprocal_rectangle_density tp rp leP I J iBox jBox a b aNorm bNorm
    phasePos (by norm_num) (by norm_num) nonnegρ nonnegτ iDensity jDensity
    (fun _ _ => (ordinary_lag_budgets rp).1) (fun _ _ => (ordinary_lag_budgets rp).2)

theorem rectangle_D7 {width A fold T P R : ℕ} (widthTwo : 2 ≤ width)
    (foldPos : 0 < fold) (tp : 0 < T) (rp : 0 < R) (leP : R ≤ P)
    (I J : Finset ℕ) (a b : ℕ → ℂ)
    (iBox : I ⊆ Ico T (2*T)) (jBox : J ⊆ Ico P (2*P))
    (aNorm : ∀ m ∈ I, ‖a m‖ ≤ 1) (bNorm : ∀ n ∈ J, ‖b n‖ ≤ 1)
    (fits : ∀ m ∈ I, ∀ n ∈ J, 0 < fold*(m*n) ∧ Odd (fold*(m*n)) ∧ fold*(m*n) ≤ A)
    {X ρ τ : ℝ} (xp : 0 < X) (lo : X/2 ≤ A) (hi : (A:ℝ)+2*halfRadius width ≤ X)
    (nonnegρ : 0 ≤ ρ) (nonnegτ : 0 ≤ τ)
    (iDensity : (I.card:ℝ) ≤ τ*T) (jDensity : (J.card:ℝ) ≤ ρ*P) :
    let S := X/(2*halfRadius width)
    let D : ℝ := (T:ℝ)*P
    ‖rectangle width A fold I J a b‖ ≤
      sqrt (ρ*τ*(1+(R:ℝ)/P)) *
        (sqrt (halfTentClosedSquare S (D^2/R) ((4/15:ℝ)*T*P^2*sqrt ((R:ℝ)/P)) 0) +
          2.55*sqrt ((128/3:ℝ)*((4/3:ℝ)*D^2*sqrt ((P:ℝ)/R))*sqrt (4*fold*D/X))) := by
  intro S D
  let r := halfRadius width
  let scale : ℝ := ((2*fold:ℕ):ℝ)
  let aspect := scale*T*P/r
  let densityFactor := sqrt (ρ*τ*(1+(R:ℝ)/P))
  let d := D^2/R
  let c := (4/15:ℝ)*T*P^2*sqrt ((R:ℝ)/P)
  let e := (4/3:ℝ)*D^2*sqrt ((P:ℝ)/R)
  let tail := (128/3:ℝ)*e*sqrt (4*fold*D/X)
  let u (i : ℕ) := ((i+1:ℕ):ℝ)/aspect
  let mode (i : ℕ) := densityFactor * (sqrt (halfTentMajorantSquare S d c 0 (u i)) + sqrt tail)
  have rPos : 0 < r := by dsimp [r,halfRadius]; omega
  have tPos : (0:ℝ) < T := by exact_mod_cast tp
  have pPos : (0:ℝ) < P := by exact_mod_cast rp.trans_le leP
  have fPos : (0:ℝ) < fold := by exact_mod_cast foldPos
  have aPos : 0 < aspect := by dsimp [aspect,scale,D]; positivity
  have SPos : 0 < S := by dsimp [S,r] at *; positivity
  have win (x : ℝ) (hx : x ∈ Set.Icc (A:ℝ) ((A:ℝ)+2*r)) : X/2 ≤ x ∧ x ≤ X :=
    ⟨lo.trans hx.1,hx.2.trans hi⟩
  have axis {Q : Finset ℕ} {M : ℕ} (inBox : Q ⊆ Ico M (2*M)) (q : ℕ) (hq : q ∈ Q) :
      (M:ℝ) ≤ q ∧ (q:ℝ) ≤ 2*(M:ℝ) :=
    ⟨by exact_mod_cast (mem_Ico.mp (inBox hq)).1,by exact_mod_cast (mem_Ico.mp (inBox hq)).2.le⟩
  refine rectangle_of_modes widthTwo foldPos I J a b tPos pPos (axis iBox) (axis jBox)
    aNorm bNorm fits mode (fun i => by dsimp [mode,densityFactor]; positivity) ?_ ?_
  · intro i k which x hx v w hv hw
    obtain ⟨xlo,xhi⟩ := win x hx
    have xPos : 0 < x := (by positivity : 0 < X/2).trans_le xlo
    have kNe : k ≠ 0 := by rcases which with rfl | rfl <;> omega
    let t := (k:ℝ)*(x/scale)
    have tNe : t ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr kNe) (by dsimp [scale]; positivity)
    have kAbs : |(k:ℝ)| = ((i+1:ℕ):ℝ) := by
      rcases which with rfl | rfl <;>
        simp only [Int.cast_neg, Int.cast_natCast, abs_neg,
          abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (i+1))]
    have arg : |t|/((T:ℝ)*P) = u i*(x/r) := by
      dsimp [t,u,aspect,D]
      rw [abs_mul,abs_of_pos (by dsimp [scale]; positivity : 0 < x/scale),kAbs]
      field_simp
    have bound := phase_square_D7 tp rp leP I J v w iBox jBox hv hw
      tNe nonnegρ nonnegτ iDensity jDensity
    rw [arg] at bound
    have spreadHi : x/r ≤ 2*S := by
      have re : (2:ℝ)*S = X/r := by dsimp [S,r]; field_simp
      rw [re]
      exact div_le_div_of_nonneg_right xhi (by positivity)
    have ui : 0 < u i := by dsimp [u]; positivity
    have plus : sqrt (u i*(x/r)) ≤ (3/2)*sqrt S*sqrt (u i) := by
      have rt := sqrt_le_sqrt spreadHi
      rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 2)] at rt
      have c2 : sqrt (2:ℝ) ≤ 3/2 := (sqrt_le_left (by norm_num)).mpr (by norm_num)
      rw [sqrt_mul ui.le, mul_comm (sqrt (u i))]
      exact mul_le_mul_of_nonneg_right (rt.trans (mul_le_mul_of_nonneg_right c2 (sqrt_nonneg _)))
        (sqrt_nonneg _)
    have phaseLower : X/(4*fold*D) ≤ u i*(x/r) := by
      have ki : (1:ℝ) ≤ ((i+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos i
      rw [← arg, abs_mul, abs_of_pos (by dsimp [scale]; positivity : 0 < x/scale), kAbs]
      have lower : X/2 ≤ ((i+1:ℕ):ℝ)*x := xlo.trans (le_mul_of_one_le_left xPos.le ki)
      change X/(4*fold*D) ≤ ((i+1:ℕ):ℝ)*(x/scale)/D
      rw [← mul_div_assoc, div_div, show 4*(fold:ℝ)*D = 2*(scale*D) by dsimp [scale]; push_cast; ring,
        ← div_div]
      exact div_le_div_of_nonneg_right lower (by dsimp [scale,D]; positivity)
    have minus : (sqrt (u i*(x/r)))⁻¹ ≤ sqrt (4*fold*D/X) := by
      calc
        _ ≤ (sqrt (X/(4*fold*D)))⁻¹ :=
          inv_anti₀ (sqrt_pos.mpr (by positivity)) (sqrt_le_sqrt phaseLower)
        _ = _ := by rw [← sqrt_inv, inv_div]
    have shape : frequencySquare T P R (4/15) (4/3) (u i*(x/r)) ≤
        halfTentMajorantSquare S d c 0 (u i) + tail := by
      have p := mul_le_mul_of_nonneg_left plus (by dsimp [c]; positivity : 0 ≤ 8*c)
      have q := mul_le_mul_of_nonneg_left minus (by dsimp [e]; positivity : 0 ≤ (128/3:ℝ)*e)
      calc
        _ = d + (8*c)*sqrt (u i*(x/r)) + ((128/3:ℝ)*e)*(sqrt (u i*(x/r)))⁻¹ := by
          dsimp only [frequencySquare,d,c,e,D]
          rw [div_eq_mul_inv (((128/3:ℝ)*(4/3)*(T*P)^2)*sqrt ((P:ℝ)/R))]
          ring
        _ ≤ d + (8*c)*((3/2)*sqrt S*sqrt (u i)) + tail :=
          add_le_add (add_le_add le_rfl p) q
        _ = _ := by simp [halfTentMajorantSquare]
    have sqBound := bound.trans (mul_le_mul_of_nonneg_left shape (by positivity))
    apply (Real.le_sqrt_of_sq_le sqBound).trans
    rw [sqrt_mul (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
    have mainNN : 0 ≤ halfTentMajorantSquare S d c 0 (u i) := by
      unfold halfTentMajorantSquare
      dsimp [d,c]
      positivity
    have tailNN : 0 ≤ tail := by dsimp [tail,e]; positivity
    apply (sqrt_le_left (by positivity)).mpr
    nlinarith only [sq_sqrt mainNN,sq_sqrt tailNN,
      mul_nonneg (sqrt_nonneg (halfTentMajorantSquare S d c 0 (u i))) (sqrt_nonneg tail)]
  · intro count
    change (∑ i ∈ range count, omega aspect (i+1:ℕ)*mode i) ≤ _
    have pull (i : ℕ) : omega aspect (i+1:ℕ)*mode i =
        densityFactor*(omega aspect (i+1:ℕ)*sqrt (halfTentMajorantSquare S d c 0 (u i)) +
          omega aspect (i+1:ℕ)*sqrt tail) := by
      dsimp only [mode]
      ring
    simp_rw [pull, ← mul_sum, sum_add_distrib, ← sum_mul]
    apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
    apply add_le_add
    · exact halfTent_D7_frequency_budget SPos
        (by dsimp [d]; positivity) (by dsimp [c]; positivity) le_rfl aPos _
    · apply mul_le_mul_of_nonneg_right _ (sqrt_nonneg _)
      apply le_trans _ (half_moments aPos).1
      have h := (moment_bound (e:=0) aPos (by norm_num) (by norm_num)).1
      simpa [moment] using (h.sum_le_tsum (range count) (fun i _ => by unfold omega; positivity))

#print axioms rectangle_D7

end
end OppermannP2.ScoreSieveOddTent
