import OppermannP2.Analytic.ScoreSieveOddTent
import OppermannP2.Analytic.TentTailRectangle

/-! A common dilation of the cell moduli changes the phase and the
Fourier cutoff, without changing either physical coefficient axis. -/

namespace OppermannP2.ScoreSieveOddTent

open Finset LegendreP2.Bilinear LegendreP2.TentFourier
open scoped ComplexConjugate
open private complexUnitCoeffs from OppermannP2.Analytic.TentTailRectangle

noncomputable section

private def timesEmbedding (scale : ℕ) (positive : 0 < scale) : ℕ ↪ ℕ :=
  ⟨fun n => scale*n, fun _ _ h => Nat.eq_of_mul_eq_mul_left positive h⟩

private theorem rectPhase_map {scale : ℕ} (positive : 0 < scale)
    (I J : Finset ℕ) (a b : ℕ → ℂ) (k : ℤ) (x : ℝ) :
    rectPhase (I.map (timesEmbedding scale positive)) J a b k x =
      rectPhase I J (fun m => a (scale*m)) b k (x/scale) := by
  unfold rectPhase
  rw [sum_map]
  apply sum_congr rfl
  intro m _
  apply sum_congr rfl
  intro n _
  change a (scale*m) * b n *
    LegendreP2.Bilinear.phase ((k:ℝ)*(x/((scale*m*n:ℕ):ℝ))) = _
  simp only [Nat.cast_mul, div_div, mul_assoc]

/-- Both Fourier representations remain separated after a common
dilation. The frequency estimate runs on the original axes at phase
parameter `x/scale`, with aspect ratio `scale*M*N/radius`. -/
theorem scaled_mode_bound {scale radius : ℕ} (positive : 0 < scale) (radiusPos : 0 < radius)
    (I J : Finset ℕ) (a b : ℕ → ℂ)
    {M N center cost : ℝ} {k : ℤ} (nonzero : k ≠ 0) (mPos : 0 < M) (nPos : 0 < N)
    (mAxis : ∀ m ∈ I, M ≤ (m:ℝ) ∧ (m:ℝ) ≤ 2*M)
    (nAxis : ∀ n ∈ J, N ≤ (n:ℝ) ∧ (n:ℝ) ≤ 2*N)
    (aNorm : ∀ m ∈ I, ‖a m‖ ≤ 1) (bNorm : ∀ n ∈ J, ‖b n‖ ≤ 1)
    (costNonneg : 0 ≤ cost)
    (bound : ∀ x ∈ Set.Icc (center-radius) (center+radius), ∀ u v : ℕ → ℂ,
      (∀ m ∈ I, ‖u m‖ ≤ 1) → (∀ n ∈ J, ‖v n‖ ≤ 1) →
      ‖rectPhase I J u v k (x/scale)‖ ≤ cost) :
    ‖scaledMode scale radius I J a b center k‖ ≤
      LegendreP2.TentFourier.omega ((scale*M)*N/radius) (k:ℝ) * cost/2 := by
  let I' := I.map (timesEmbedding scale positive)
  let a' : ℕ → ℂ := fun m => a (m/scale)
  have sPos : (0:ℝ) < scale := by exact_mod_cast positive
  have rPos : (0:ℝ) < radius := by exact_mod_cast radiusPos
  have sM : 0 < (scale:ℝ)*M := mul_pos sPos mPos
  have scaleNe : (scale:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr positive.ne'
  have aLift (m : ℕ) : a' (scale*m) = a m := by simp [a', Nat.mul_div_cancel_left m positive]
  have hp (m : ℕ) (hm : m ∈ I) : 0 < m := by exact_mod_cast mPos.trans_le (mAxis m hm).1
  have hq (n : ℕ) (hn : n ∈ J) : 0 < n := by exact_mod_cast nPos.trans_le (nAxis n hn).1
  have hp' (m : ℕ) (hm : m ∈ I') : 0 < m := by
    obtain ⟨z, hz, rfl⟩ := mem_map.mp hm
    exact Nat.mul_pos positive (hp z hz)
  have ident : rectMode I' J a' b radius center k =
      scaledMode scale radius I J a b center k := by
    unfold rectMode I' scaledMode
    rw [sum_map]
    apply sum_congr rfl
    intro m _
    apply sum_congr rfl
    intro n _
    change a' (scale*m) * b n * halfTentHighMode radius ((scale*m)*n) center k = _
    rw [aLift, mul_assoc scale m n]
  rw [← ident]
  obtain ⟨aLow,aHigh⟩ := complexUnitCoeffs a I mPos mAxis aNorm
  obtain ⟨bLow,bHigh⟩ := complexUnitCoeffs b J nPos nAxis bNorm
  refine combine_modes rPos sM nPos (Int.cast_ne_zero.mpr nonzero) costNonneg ?_ ?_
  · apply low_mode_bound radiusPos I' J a' b hp' hq nonzero sM nPos
    intro x hx
    rw [rectPhase_map positive]
    apply bound x hx _ _ ?_ bLow
    intro m hm
    have hmNe : (m:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hp m hm).ne'
    have coeff : a' (scale*m)*(((scale:ℝ)*M:ℝ):ℂ)/(scale*m:ℕ) = a m*M/m := by
      rw [aLift]
      push_cast
      field_simp
    change ‖a' (scale*m)*(((scale:ℝ)*M:ℝ):ℂ)/(scale*m:ℕ)‖ ≤ 1
    rw [coeff]
    exact aLow m hm
  · apply high_mode_bound I' J a' b sM nPos
    intro x hx
    rw [rectPhase_map positive]
    apply bound x hx _ _ ?_ bHigh
    intro m hm
    have coeff : a' (scale*m)*(scale*m:ℕ)/(2*(((scale:ℝ)*M:ℝ):ℂ)) = a m*m/(2*M) := by
      rw [aLift]
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr mPos.ne']
    change ‖a' (scale*m)*(scale*m:ℕ)/(2*(((scale:ℝ)*M:ℝ):ℂ))‖ ≤ 1
    rw [coeff]
    exact aHigh m hm

/-- The phase and lattice transformations precede the absolute sum
over frequencies. This single estimate serves the original rectangle
and every odd coprimality fold. -/
theorem rectangle_of_modes {width A fold : ℕ} (widthTwo : 2 ≤ width) (foldPos : 0 < fold)
    (I J : Finset ℕ) (a b : ℕ → ℂ) {M N cap : ℝ}
    (mPos : 0 < M) (nPos : 0 < N)
    (mAxis : ∀ m ∈ I, M ≤ (m:ℝ) ∧ (m:ℝ) ≤ 2*M)
    (nAxis : ∀ n ∈ J, N ≤ (n:ℝ) ∧ (n:ℝ) ≤ 2*N)
    (aNorm : ∀ m ∈ I, ‖a m‖ ≤ 1) (bNorm : ∀ n ∈ J, ‖b n‖ ≤ 1)
    (fits : ∀ m ∈ I, ∀ n ∈ J, 0 < fold*(m*n) ∧ Odd (fold*(m*n)) ∧ fold*(m*n) ≤ A)
    (mode : ℕ → ℝ) (modeNonneg : ∀ i, 0 ≤ mode i)
    (bound : ∀ (i : ℕ) (k : ℤ), k = (i+1:ℕ) ∨ k = -(i+1:ℕ) →
      ∀ x ∈ Set.Icc (A:ℝ) ((A:ℝ)+2*halfRadius width), ∀ u v : ℕ → ℂ,
      (∀ m ∈ I, ‖u m‖ ≤ 1) → (∀ n ∈ J, ‖v n‖ ≤ 1) →
      ‖rectPhase I J u v k (x/(2*fold:ℕ))‖ ≤ mode i)
    (budget : ∀ count,
      (∑ i ∈ range count, omega (((2*fold:ℕ):ℝ)*M*N/halfRadius width) (i+1:ℕ) * mode i) ≤ cap) :
    ‖rectangle width A fold I J a b‖ ≤ cap := by
  let r := halfRadius width
  let c : ℝ := A+r
  let scale := 2*fold
  let f (k : ℤ) := conj (phase ((k:ℝ)/2)) * scaledMode scale r I J a b c k
  have rPos : 0 < r := by dsimp [r, halfRadius]; omega
  have sPos : 0 < scale := by dsimp [scale]; omega
  have interval : Set.Icc (c-r) (c+r) = Set.Icc (A:ℝ) ((A:ℝ)+2*r) := by
    rw [show c-(r:ℝ) = A by dsimp [c]; ring,
      show c+(r:ℝ) = (A:ℝ)+2*r by dsimp [c]; ring]
  have series : HasSum f (rectangle width A fold I J a b) :=
    rectangle_series widthTwo I J a b fits
  have zero : f 0 = 0 := by simp [f, scaledMode, halfTentHighMode]
  have normMode (i : ℕ) (k : ℤ) (which : k = (i+1:ℕ) ∨ k = -(i+1:ℕ)) :
      ‖f k‖ ≤ omega ((scale:ℝ)*M*N/r) (i+1:ℕ) * mode i / 2 := by
    have ne : k ≠ 0 := by rcases which with rfl | rfl <;> omega
    have est := scaled_mode_bound sPos rPos I J a b ne mPos nPos mAxis nAxis aNorm bNorm
      (modeNonneg i) (by rw [interval]; exact bound i k which)
    have switch : omega ((scale:ℝ)*M*N/r) (k:ℝ) =
        omega ((scale:ℝ)*M*N/r) (i+1:ℕ) := by
      rcases which with rfl | rfl
      · simp
      · simp only [Int.cast_neg, Int.cast_natCast, omega, div_neg, neg_sq]
    rw [switch] at est
    simpa only [f, norm_mul, Complex.norm_conj, phase_norm, one_mul] using est
  apply signed_sum_le series zero _ budget
  intro i
  linarith only [normMode i (i+1:ℕ) (.inl rfl), normMode i (-(i+1:ℕ)) (.inr rfl)]

#print axioms scaled_mode_bound
#print axioms rectangle_of_modes

end
end OppermannP2.ScoreSieveOddTent
