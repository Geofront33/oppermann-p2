import OppermannP2.Analytic.AdaptiveFirstD9Verified

/-! Moving the D6 prices from quarter-height 1956 to 1957. The same
support and directional word bound all of the clipped pair rectangles. -/

namespace OppermannP2.AdaptivePairD6Decay

open Finset Real BrunBudget AdaptivePairD6Prices
open AdaptivePairD6Rectangle (density)
open AdaptivePairD6AggregatePrice (prefixPrice)
open AdaptiveLaneDensity (bin)
open AdaptiveSupport (Brackets)
open AdaptiveWindow (moduli)
open HalfTable (quarterPrefix halfTableVolume)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open private AdaptiveFirstLedger.enough_height from OppermannP2.Analytic.AdaptiveFirstLedger

noncomputable section

private theorem height_factor : binaryPower (-(3/32:ℝ)) ≤ (15/16:ℝ) := by
  have hp : binaryPower (-(3/32:ℝ)) ^ 32 = (1/8:ℝ) := by
    unfold binaryPower
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    have ex : -(3/32:ℝ)*(32:ℕ) = -(3:ℕ) := by norm_num
    rw [ex, Real.rpow_neg (by norm_num), Real.rpow_natCast]
    norm_num
  apply (pow_le_pow_iff_left₀ (binaryPower_pos _).le (by norm_num) (by decide : (32:ℕ) ≠ 0)).mp
  rw [hp]
  norm_num

private theorem power_step {x y : ℝ} (h : y ≤ x - 3/32) :
    binaryPower y ≤ (15/16:ℝ)*binaryPower x := by
  calc
    _ ≤ binaryPower (-(3/32:ℝ)+x) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ = binaryPower (-(3/32:ℝ))*binaryPower x := Real.rpow_add (by norm_num) _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right height_factor (binaryPower_pos _).le

private theorem diag_step (a p t : ℕ) : diag (a+1) p t ≤ (15/16:ℝ)*diag a p t := by
  apply power_step
  unfold diagonalNumerator
  push_cast
  linarith

private theorem pos_step (a p t : ℕ) : pos (a+1) p t ≤ (15/16:ℝ)*pos a p t := by
  apply power_step
  unfold positiveNumerator
  push_cast
  linarith

private theorem neg_step (a p t : ℕ) : neg (a+1) p t ≤ (15/16:ℝ)*neg a p t := by
  apply power_step
  unfold negativeNumerator
  push_cast
  linarith

private theorem scaled_mul {x y c : ℝ} (h : x ≤ (15/16:ℝ)*y) (hc : 0 ≤ c) :
    c*x ≤ (15/16:ℝ)*(c*y) := by
  rw [mul_left_comm (15/16:ℝ)]
  exact mul_le_mul_of_nonneg_left h hc

private theorem scaled_add {x₁ x₂ y₁ y₂ : ℝ}
    (h₁ : x₁ ≤ (15/16:ℝ)*y₁) (h₂ : x₂ ≤ (15/16:ℝ)*y₂) :
    x₁+x₂ ≤ (15/16:ℝ)*(y₁+y₂) := by
  rw [mul_add]
  exact add_le_add h₁ h₂

private theorem scaled_min {x₁ x₂ y₁ y₂ : ℝ}
    (h₁ : x₁ ≤ (15/16:ℝ)*y₁) (h₂ : x₂ ≤ (15/16:ℝ)*y₂) :
    min x₁ x₂ ≤ (15/16:ℝ)*min y₁ y₂ := by
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 15/16)]
  exact min_le_min h₁ h₂

private theorem density_nonneg (p : ℕ) : 0 ≤ density p := by unfold density; positivity

theorem left_step (a p t : ℕ) (u : ℝ) :
    leftPrice (a+1) p t u ≤ (15/16:ℝ)*leftPrice a p t u := by
  have := density_nonneg p
  unfold leftPrice leftDiag leftPos leftNeg
  simp only [mul_comm _ (sqrt u)]
  apply scaled_mul _ (sqrt_nonneg _)
  exact scaled_add (scaled_add (scaled_mul (diag_step a p t) (by positivity))
    (scaled_mul (pos_step a p t) (by positivity))) (scaled_mul (neg_step a p t) (by positivity))

theorem right_step (a p t : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    rightPrice (a+1) p t u ≤ (15/16:ℝ)*rightPrice a p t u := by
  have := density_nonneg p
  unfold rightPrice rightDiag rightPos rightNeg
  rw [mul_comm (_*diag (a+1) t p),mul_comm (_*diag a t p),
      mul_comm (_*pos (a+1) t p),mul_comm (_*pos a t p),
      mul_comm (_*neg (a+1) t p),mul_comm (_*neg a t p)]
  exact scaled_add (scaled_add
    (scaled_mul (scaled_mul (diag_step a t p) (by positivity)) (sqrt_nonneg _))
    (scaled_mul (scaled_mul (pos_step a t p) (by positivity)) hu))
    (scaled_mul (scaled_mul (neg_step a t p) (by positivity)) (by positivity))

theorem prefix_step (a p t : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    prefixPrice (a+1) p t u ≤ (15/16:ℝ)*prefixPrice a p t u :=
  scaled_min (scaled_mul (left_step a p t u) (by norm_num)) (right_step a p t hu)

theorem selected_step (a p t : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    selectedPrice (a+1) p t u ≤ (15/16:ℝ)*selectedPrice a p t u := by
  have h₁ := left_step a p t u
  have h₂ := right_step a p t hu
  have h₃ := left_step a p (t+1) (u/2)
  have h₄ := right_step a p (t+1) (by positivity : 0 ≤ u/2)
  exact scaled_min (scaled_add (scaled_min h₁ h₂) (scaled_min h₃ h₄))
    (scaled_min (scaled_mul (scaled_add h₁ h₃) (by norm_num))
      (scaled_mul (scaled_add h₂ h₄) (by norm_num)))

set_option exponentiation.threshold 10000 in
/-- The next quarter-height uses a downward rescaling of the previous
spatial word, rounded upward to the next integer. -/
theorem spatial_bound_of_counts (theta : Theta4) {n A p q level w : ℕ}
    (hn : 1999 ≤ n) (hA : A=n^2 ∨ A=n*(n+1))
    (score : (2:ℕ)^1957 ≤ (n^2+2*n)^4) (pmin : 47 ≤ p) (pqlt : p < q)
    (big : 15 ≤ level/4) (lev : level % 8 = 0)
    {rows : Bool → ℕ → Finset (Finset ℕ)}
    (brackets : Brackets (quarterPrefix (AdaptivePairHarmonic.cut p)) rows)
    (support : ℕ → ℕ)
    (counts : ∀ k ∈ Icc 1 15, ((bin (rows false level) (level/4-k)).card:ℝ) ≤
      value (support k)*(2:ℝ)^(level/4-k:ℕ))
    (word : AdaptivePairSpatialWord.spatial p q level support = some w) :
    |halfTentRectangle n A ((AdaptivePairHarmonic.box p q).image (fun r => (r.1*r.2:ℕ)))
      (moduli (rows false level)) (fun _ => 1) AdaptiveWindow.sign|
      ≤ AdaptiveWords.profileValue (scaleWord w 15 16)*halfTableVolume n 190 := by
  let X := sqrt ((n:ℝ)^2+2*n)
  let V := halfTableVolume n 190
  let K := ((62*190:ℕ):ℝ)/100
  let price := fun a => (7/2:ℝ)*prefixPrice a p (q+(level/4-15)) (density q) +
    ∑ k ∈ Icc 1 15, selectedPrice a p (q+(level/4-k)) (density q*value (support k))
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have xp : 0 < X := by dsimp [X]; positivity
  have vp : 0 ≤ V := by
    unfold V halfTableVolume
    exact mul_nonneg (Nat.cast_nonneg _) (LegendreP2.BlockSieve.V_pos
      (fun _ hp => (HalfTable.mem_quarterPrefix.mp hp).1)).le
  have norm : X ≤ K*V := by
    have base := ExplicitPrimeEstimates.half_normalization (n := n) (Z := 190) theta hn (by decide)
    change sqrt (((n^2+2*n:ℕ):ℝ)) ≤ (31:ℝ)/50*190*halfTableVolume n 190 at base
    simpa only [X,K,V,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
      show (31:ℝ)/50*190 = (62*190:ℝ)/100 by norm_num] using base
  have estimate := AdaptivePairD6AggregatePrice.clipped_box_bound theta hn hA score pmin pqlt big
    (show level ≤ 4*(level/4) by omega) brackets (fun k => value (support k)) counts
  change _ / X ≤ price (1956+1) at estimate
  have pn := (div_nonneg (abs_nonneg _) xp.le).trans estimate
  have cost : K*price 1956 ≤ value w := AdaptivePairSpatialSound.spatial_sum_bound
    (by omega : 0 < p) (by omega : 0 < q) big support word
  have shifted : price (1956+1) ≤ (15/16:ℝ)*price 1956 := by
    dsimp only [price]
    apply scaled_add (scaled_mul (prefix_step 1956 p _ (density_nonneg q)) (by norm_num))
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro k _
    have := density_nonneg q
    exact selected_step 1956 p _ (by unfold value; positivity)
  have cost' : K*price (1956+1) ≤ value (scaleWord w 15 16) :=
    (scaled_mul shifted (by dsimp [K]; positivity)).trans
      ((mul_le_mul_of_nonneg_left cost (by norm_num)).trans (by
        simpa only [Nat.cast_ofNat] using scaleWord_sound w 15 16 (by decide)))
  have eq : AdaptiveWords.profileValue (scaleWord w 15 16) = value (scaleWord w 15 16) := by
    simp only [AdaptiveWords.profileValue,value,unit,Nat.cast_pow,Nat.cast_ofNat]
  rw [eq]
  calc
    _ ≤ price (1956+1)*X := (div_le_iff₀ xp).mp estimate
    _ ≤ price (1956+1)*(K*V) := mul_le_mul_of_nonneg_left norm pn
    _ = (K*price (1956+1))*V := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right cost' vp

open AdaptivePairCandidates (entry all_checked rectangle)
open AdaptivePairSpatialData (atBin all_spatial_words)

set_option exponentiation.threshold 10000 in
/-- Each of the 614 certified pair rectangles admits the reduced price
at the next quarter-height. -/
theorem spatial (theta : Theta4) (root : ThetaRoot) {n A i : ℕ}
    (height : 2^1957 ≤ (n^2+2*n)^4) (hA : A=n^2 ∨ A=n*(n+1)) (fit : i < 614) :
    |rectangle n A (entry i)| ≤
      AdaptiveWords.profileValue (scaleWord (entry i).spatial 15 16)*halfTableVolume n 190 := by
  have oldHeight : 2^1956 ≤ (n^2+2*n)^4 :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 1956 ≤ 1957)).trans height
  let c := entry i
  obtain ⟨plo,phi,pq,_,_,_,_,_,_⟩ := all_checked fit
  have bracket := AdaptivePairError.brackets root c.penalty16 plo phi
  have words := all_spatial_words fit
  have big := AdaptivePairCandidateCounts.lastBit_ge fit
  refine spatial_bound_of_counts theta (AdaptiveFirstLedger.enough_height oldHeight) hA height
    plo pq (by omega) words.2.1 bracket (fun k => (atBin i k).2) ?_ words.1
  intro k hk
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using AdaptivePairCandidateCounts.counts root fit hk

end
end OppermannP2.AdaptivePairD6Decay
