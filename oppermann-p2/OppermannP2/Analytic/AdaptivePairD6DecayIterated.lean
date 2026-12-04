import OppermannP2.Analytic.AdaptivePairD6Decay

/-! The original pair spatial words after any number of quarter-height increments. -/

namespace OppermannP2.AdaptivePairD6DecayIterated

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

open AdaptivePairD6Decay (prefix_step selected_step)
open private AdaptivePairD6Decay.scaled_add AdaptivePairD6Decay.scaled_mul
  AdaptivePairD6Decay.density_nonneg from OppermannP2.Analytic.AdaptivePairD6Decay

noncomputable section

set_option exponentiation.threshold 10000 in
/-- Quarter-height steps yield a downward rescaling of the first
spatial word, rounded upward to the next integer. -/
theorem spatial_bound_of_counts (theta : Theta4) {n A p q level w k : ℕ}
    (hn : 1999 ≤ n) (hA : A=n^2 ∨ A=n*(n+1))
    (score : (2:ℕ)^(1956+k) ≤ (n^2+2*n)^4) (pmin : 47 ≤ p) (pqlt : p < q)
    (big : 15 ≤ level/4) (lev : level % 8 = 0)
    {rows : Bool → ℕ → Finset (Finset ℕ)}
    (brackets : Brackets (quarterPrefix (AdaptivePairHarmonic.cut p)) rows)
    (support : ℕ → ℕ)
    (counts : ∀ k ∈ Icc 1 15, ((bin (rows false level) (level/4-k)).card:ℝ) ≤
      value (support k)*(2:ℝ)^(level/4-k:ℕ))
    (word : AdaptivePairSpatialWord.spatial p q level support = some w) :
    |halfTentRectangle n A ((AdaptivePairHarmonic.box p q).image (fun r => (r.1*r.2:ℕ)))
      (moduli (rows false level)) (fun _ => 1) AdaptiveWindow.sign|
      ≤ AdaptiveWords.profileValue (scaleWord w (15^k) (16^k))*halfTableVolume n 190 := by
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
  change _ / X ≤ price (1956+k) at estimate
  have pn := (div_nonneg (abs_nonneg _) xp.le).trans estimate
  have cost : K*price 1956 ≤ value w := AdaptivePairSpatialSound.spatial_sum_bound
    (by omega : 0 < p) (by omega : 0 < q) big support word
  have step (a : ℕ) : price (a+1) ≤ (15/16:ℝ)*price a := by
    dsimp only [price]
    apply AdaptivePairD6Decay.scaled_add
      (AdaptivePairD6Decay.scaled_mul (prefix_step a p _ (AdaptivePairD6Decay.density_nonneg q)) (by norm_num))
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro k _
    have := AdaptivePairD6Decay.density_nonneg q
    exact selected_step a p _ (by unfold value; positivity)
  have shifted (j : ℕ) : price (1956+j) ≤ (15/16:ℝ)^j*price 1956 := by
    induction j with
    | zero => simp
    | succ k ih =>
      calc
        _ ≤ (15/16:ℝ)*price (1956+k) := step (1956+k)
        _ ≤ (15/16:ℝ)*((15/16:ℝ)^k*price 1956) :=
          mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = _ := by rw [pow_succ]; ring
  have cost' : K*price (1956+k) ≤ value (scaleWord w (15^k) (16^k)) := by
    have nonneg : 0 ≤ K := by dsimp [K]; positivity
    calc
      _ ≤ K*((15/16:ℝ)^k*price 1956) := mul_le_mul_of_nonneg_left (shifted k) nonneg
      _ = (15/16:ℝ)^k*(K*price 1956) := mul_left_comm _ _ _
      _ ≤ (15/16:ℝ)^k*value w := mul_le_mul_of_nonneg_left cost (by positivity)
      _ ≤ _ := by
        simpa only [Nat.cast_pow,Nat.cast_ofNat,div_pow] using
          scaleWord_sound w (15^k) (16^k) (by positivity)
  have eq : AdaptiveWords.profileValue (scaleWord w (15^k) (16^k)) = value (scaleWord w (15^k) (16^k)) := by
    simp only [AdaptiveWords.profileValue,value,unit,Nat.cast_pow,Nat.cast_ofNat]
  rw [eq]
  calc
    _ ≤ price (1956+k)*X := (div_le_iff₀ xp).mp estimate
    _ ≤ price (1956+k)*(K*V) := mul_le_mul_of_nonneg_left norm pn
    _ = (K*price (1956+k))*V := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right cost' vp

open AdaptivePairCandidates (entry all_checked rectangle)
open AdaptivePairSpatialData (atBin all_spatial_words)

set_option exponentiation.threshold 10000 in
/-- Each of the 614 certified pair rectangles admits the reduced price
at quarter-height 1956+k. -/
theorem spatial (theta : Theta4) (root : ThetaRoot) {n A i k : ℕ}
    (height : 2^(1956+k) ≤ (n^2+2*n)^4) (hA : A=n^2 ∨ A=n*(n+1)) (fit : i < 614) :
    |rectangle n A (entry i)| ≤
      AdaptiveWords.profileValue (scaleWord (entry i).spatial (15^k) (16^k))*halfTableVolume n 190 := by
  have oldHeight : 2^1956 ≤ (n^2+2*n)^4 :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right 1956 k)).trans height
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
end OppermannP2.AdaptivePairD6DecayIterated
