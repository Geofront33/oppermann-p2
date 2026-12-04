import OppermannP2.HalfJointFirstClampedRefinedSound
import OppermannP2.HalfJointFirstClampedRefinedQuotes

namespace OppermannP2.HalfJoint.FirstClamped.Refined

open Finset LegendreP2 FiniteSieve
open LegendreP2.Cutpoints (edge)
open LegendreP2.Greaves (score)
open LegendreP2.Joint.Packed (State start update amount view base)
open LegendreP2.Joint.Packed.Stream (medium charge charge_bounds joined)
open LegendreP2.Joint.Packed.Refined (snapshot next start_ok stream_level)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open private base_set from LegendreP2.JointStreamAffine
open private edge_mono from LegendreP2.Cutpoints

noncomputable section

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 14000

local instance : Joint.Packed.Stream.Layout := Joint.Packed.Refined.layout

theorem cap_eq {states : ℕ → State} (init : start baseWord = some (states 0))
    {i lane k : ℕ} (steps : ∀ j < i, update baseWord (states j) (group j) = some (states (j+1)))
    (live : 4*lane ≤ top) :
    clampedRootFee 12792 masterY (-672) (hardAt i) (channels (states i)) (4*lane) k =
      Joint.Packed.Stream.cap (states i) 12792 k (3182+lane) := by
  obtain ⟨p,n⟩ := hard_read init steps live
  unfold clampedRootFee Joint.Packed.Stream.cap channels
  rw [affine_amount,p,n,Nat.mul_div_cancel_left _ (by decide)]
  rfl

theorem bounded_quote (root : ThetaRoot) {n left p : ℕ} (large : 511 ≤ n)
    (row : InFiniteScore low 13128 n) (prime : p.Prime) (rough : 2^16 ≤ p)
    (last : (p:ℝ) < edge 12792) (cert : RefinedQuotes.admissible (smallScore p)) :
    (p:ℝ)*((Grid.Q:ℝ)/width n)*localFee n left p (2^16) 26256 12792/12792 ≤
      FirstRefinedPrices.price (smallScore p) := by
  let k := smallScore p
  let i := pickedStage k
  let lane := (k+4)/4
  obtain ⟨index, lev, space, read⟩ := cert
  change i ≤ 351 at index
  change level i ≤ k at lev
  change level i ≤ 6732 at space
  have kt : k < 12792 := (BuchstabTwoCut.score_lt_edge prime).mpr last
  have live : 4*lane ≤ top := by unfold lane top; omega
  have placed : k+1 ≤ 4*lane := by unfold lane; omega
  have address : RefinedQuotes.address k = 3182+lane := by unfold RefinedQuotes.address lane; omega
  have init : start baseWord = some (snapshot 0) := start_ok
  have steps : ∀ j < i, update baseWord (snapshot j) (group j) = some (snapshot (j+1)) :=
    fun j hj => next j (by omega)
  have hard : HardBounds Grid.Q n left top ((2^16:ℕ).primesBelow∪medium i) (hardAt i) := by
    rw [←base_set,joined,stream_level]
    exact hard_sound root large row left index
  have state : ClampedBoundsOn (fun s => 4 ∣ s) Grid.Q n left top masterY (-672)
      (2^16:ℕ).primesBelow (medium i) (charge i) (level i) (channels (snapshot i)) := by
    rw [←base_set]
    exact state_sound root large row left init index steps
  have below : edge k ≤ (p:ℝ) :=
    le_of_not_gt (mt (BuchstabTwoCut.score_lt_edge prime).mpr (lt_irrefl k))
  have members (q : ℕ) (hq : q∈medium i) : q.Prime ∧ q<p ∧ score q<level i ∧
      score q-((26256:ℝ)-2*12792) ≤ charge i q := by
    have h : q∈MarkBuckets.bucket 2048 (level i) := by
      simpa only [medium,stream_level] using hq
    obtain ⟨qp,_,qu⟩ := Joint.Packed.bucket_mem.mp h
    have small := qu.trans_le ((edge_mono (by exact_mod_cast lev : (level i:ℝ) ≤ k)).trans below)
    have real_score : score q < level i := (Joint.Packed.in_bucket_score h).2
    exact ⟨qp,by exact_mod_cast small,real_score,by
      simpa only [Joint.Packed.rebate,Nat.cast_ofNat,show (26256:ℝ)-2*12792=672 by norm_num]
        using (charge_bounds hq).2.1⟩
  have billed : clampedRootFee 12792 masterY (-672) (hardAt i) (channels (snapshot i)) (4*lane) k ≤
      (12792:ℤ)*FirstRefinedPrices.price k := by
    rw [cap_eq init steps live,← address,← RefinedQuotes.readout (by omega : i ≤ 386)]
    exact read
  have startScore : (26256:ℝ)-2*12792 ≤ score ((2^16:ℕ):ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
    rw [HalfGreaves.score_pow_two]
    norm_num
  exact fee_at_clamped_address_on (grid:=fun s => 4 ∣ s) (masterY:=masterY) (J:=26256) (Y:=12792)
    (by decide) (by decide) prime rough last lev placed (dvd_mul_right _ _) live (by omega)
    startScore members hard state billed

theorem holdsAt_with_prices (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore low 13128 n) (checked : RefinedQuotes.check 2048 10744 = true) : HoldsAt n := by
  apply FirstRefinedPrices.holdsAt_of_checked_quotes theta root row
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^13000)) (row.1.trans cap)
  intro left _ p prime rough last
  have lo : 2048 ≤ smallScore p := by
    by_contra! small
    have h := (BuchstabTwoCut.score_lt_edge prime).mp small
    have edge_eq : edge (2048:ℕ)=(2:ℝ)^16 := by
      unfold edge
      norm_num [show (2048:ℝ)/128=(16:ℕ) by norm_num,Real.rpow_natCast]
    rw [edge_eq] at h
    exact h.not_ge (by exact_mod_cast rough)
  have hi : smallScore p < 12792 := (BuchstabTwoCut.score_lt_edge prime).mpr last
  exact bounded_quote (left:=left) root large row prime rough last (RefinedQuotes.check_cover checked lo hi)

end
end OppermannP2.HalfJoint.FirstClamped.Refined
