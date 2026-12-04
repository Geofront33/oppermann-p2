import OppermannP2.HalfJointFirstClampedRefinedVerified

/-! Physical first-row transfer from certified reciprocal group bounds. -/

namespace OppermannP2.HalfJoint.FirstPrices

noncomputable section

open LegendreP2 FiniteSieve BuchstabRead
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open Lean Elab Term Meta
set_option Elab.async false
set_option compiler.relaxedMetaCheck true
set_option maxRecDepth 60000
set_option maxHeartbeats 0

theorem holdsAt_of_price_budget_of_prefix (prefixError : HalfGreaves.MarkPrefixBound) {n marks : ℕ} {cost : ℕ → ℕ}
    (row : InFiniteScore 13000 13128 n)
    (fee : ∀ a, a=n^2 ∨ a=n*(n+1) → ∀ p : ℕ, p.Prime → 2^16 ≤ p →
      (p:ℝ) < Cutpoints.edge 12792 →
      (p:ℝ)*((Grid.Q:ℝ)/width n)*localFee n a p (2^16) 26256 12792/12792 ≤
        cost (smallScore p))
    (checked : markWord 16 12792 cost = marks)
    (positive : marks+squareWords 13000 13128 16 12792 Grid.Q <
      grossWord firstBase 13128 12792) : HoldsAt n := by
  apply holdsAt_of_first_mark_bound row _ positive
  intro a ha
  have inside (m : ℕ) (hm : m ∈ SievePointwise.halfSupport n a ((2^16:ℕ):ℝ)) : 0 < m :=
    (Nat.zero_le a).trans_lt (SievePointwise.mem_halfSupport.mp hm).1.1
  have debit := marked_readout_of_prefix prefixError (bits:=16) (Y:=12792) (J:=26256)
    (Q:=Grid.Q) (by decide) (by decide) inside cost (fee a ha)
  rw [checked] at debit
  norm_num only [Nat.cast_pow, Nat.cast_ofNat] at debit ⊢
  exact debit

end
end OppermannP2.HalfJoint.FirstPrices

namespace OppermannP2.HalfJoint.FirstRefinedPrices

noncomputable section

open LegendreP2 FiniteSieve BuchstabRead
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0

theorem holdsAt_of_checked_quotes_of_prefix (prefixError : HalfGreaves.MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 13000 13128 n)
    (fee : ∀ a, a=n^2 ∨ a=n*(n+1) → ∀ p : ℕ, p.Prime → 2^16 ≤ p →
      (p:ℝ) < Cutpoints.edge 12792 →
      (p:ℝ)*((Grid.Q:ℝ)/width n)*localFee n a p (2^16) 26256 12792/12792 ≤
        price (smallScore p)) : HoldsAt n :=
  FirstPrices.holdsAt_of_price_budget_of_prefix prefixError row fee word_checked margin.2

end
end OppermannP2.HalfJoint.FirstRefinedPrices

namespace OppermannP2.HalfJoint.FirstClamped.Refined

noncomputable section

open LegendreP2 FiniteSieve
open LegendreP2.Greaves (slice strideTable GroupCertificate)
open LegendreP2.Greaves.First (prior cell cell_certificate compressed)
open LegendreP2.FiniteSieve.Packed (Pair)
open LegendreP2.FiniteSieve.Simd (Agrees words)
open LegendreP2.FiniteSieve.SimdWords (digit checkedMulDiv)
open LegendreP2.Joint.Packed (State start update count view rule coords regs)
open LegendreP2.MarkBuckets (bucket)
open ExplicitPrimeEstimates (ThetaRoot)
open private fromBase_slice fromBase_next transition_data from LegendreP2.JointStreamFlow
set_option maxRecDepth 20000
set_option Elab.async false
local instance : Joint.Packed.Stream.Layout := Joint.Packed.Refined.layout

abbrev GroupErrorBound : Prop :=
  ∀ i : ℕ, 320 ≤ i → i < 372 →
    |Cutpoints.cumulative ⌊Cutpoints.edge (level (i+1))⌋₊ -
      Cutpoints.cumulative ⌊Cutpoints.edge (level i)⌋₊ -
      (Real.log (level (i+1):ℝ)-Real.log (level i:ℝ))| ≤
    (2/5:ℝ)/(Real.log (Cutpoints.edge (level i)))^3

theorem group_certificate_of_errors (errors : GroupErrorBound) {i : ℕ} (bound : i < 351) :
    GroupCertificate Grid.Q top (bucket (level i) (level (i+1))) (group i) 1 := by
  unfold group Joint.Packed.Refined.group
  split_ifs with early bank
  · apply cell_certificate <;> unfold level Joint.Packed.Refined.level <;> split_ifs <;> omega
  · have eq1 : Joint.PrimeSegments.scoreAt (i-192) = level i := by
      unfold Joint.PrimeSegments.scoreAt level Joint.Packed.Refined.level
      split_ifs <;> omega
    have eq2 : Joint.PrimeSegments.scoreAt (i-192+1) = level (i+1) := by
      unfold Joint.PrimeSegments.scoreAt level Joint.Packed.Refined.level
      split_ifs <;> omega
    simpa only [eq1,eq2] using Joint.PrimeSegments.group_certificate (i-192) (by omega) top
  · have cert := HalfGreaves.analytic_certificate_of_error (Q:=Grid.Q)
      (top:=Joint.Packed.stop) (a:=level i) (b:=level (i+1)) (by decide)
      (by unfold level Joint.Packed.Refined.level; split_ifs <;> omega)
      (level_mono (Nat.le_succ i))
      (by unfold level Joint.Packed.Refined.level; split_ifs <;> omega)
      (errors i (by omega) (by omega))
    exact ⟨cert.score_pos, fun t => cert.full (t.trans (by decide)), cert.primes,
      cert.scored, fun j hj => cert.enclosure j (hj.trans (by decide))⟩

theorem hard_sound_of_errors (errors : GroupErrorBound) {n hi : ℕ} (large : 511 ≤ n)
    (row : InFiniteScore low hi n) (left : ℕ) {i : ℕ} (bound : i ≤ 351) :
    HardBounds Grid.Q n left top (prior (level i)) (hardAt i) := by
  induction i with
  | zero => exact seed_sound large row left
  | succ i ih =>
    exact hard_step (level_mono (Nat.le_succ i)) (group_certificate_of_errors errors (by omega)) (ih (by omega))

end
end OppermannP2.HalfJoint.FirstClamped.Refined

namespace OppermannP2.HalfJoint.FirstClamped.Refined

noncomputable section

open Finset LegendreP2 FiniteSieve
open LegendreP2.Joint (linear actual hits)
open LegendreP2.Joint.Packed (State amount view count bias intercept env regs previous
  jointIndex residual constant Expr oldPrice scalarTerm hold old_zero old_first old_second
  extra prefix₁ offer rule stop rebate update start coords coords_get start_cells)
open LegendreP2.Joint.Direct25 (Channels term fallback)
open LegendreP2.FiniteSieve.Packed (Pair)
open LegendreP2.FiniteSieve.SimdWords (digit checkedMulDiv)
open LegendreP2.Greaves (GroupCertificate)
open LegendreP2.Greaves.First (prior bucket_disjoint)
open LegendreP2.MarkBuckets (bucket)
open ExplicitPrimeEstimates (ThetaRoot)
open private half_fallback_sound from OppermannP2.HalfJointChannels
open private transition_data from LegendreP2.JointStreamFlow
set_option maxRecDepth 15000
set_option maxHeartbeats 1700000
set_option Elab.async false
local instance : Joint.Packed.Stream.Layout := Joint.Packed.Refined.layout
open LegendreP2.Joint.Packed (base)
open LegendreP2.Joint.Packed.Stream (medium block charge joined medium_succ medium_zero
  charge_old charge_block charge_bounds)
open LegendreP2.Joint.Packed.Refined (stream_level)
open private weight_same count_live from OppermannP2.HalfJointFirstClampedRefinedSound

theorem state_sound_of_errors (errors : GroupErrorBound) {n hi : ℕ} (large : 511 ≤ n)
    (row : InFiniteScore low hi n) (left : ℕ) {states : ℕ → State}
    (init : start baseWord = some (states 0)) {i : ℕ} (bound : i ≤ 351)
    (steps : ∀ j < i, update baseWord (states j) (group j) = some (states (j+1))) :
    ClampedBoundsOn (fun s => 4 ∣ s) Grid.Q n left top masterY (-672) base (medium i)
      (charge i) (level i) (channels (states i)) := by
  have baseOK : HardBounds Grid.Q n left top base (hardAt 0) :=
    hard_sound_of_errors errors large row left (i:=0) (by decide)
  induction i with
  | zero =>
    have seedBounds := clamped_start (Y:=masterY) (-672) base (charge 0) (level 0) baseOK
    intro d s m atGrid pos live mcap anchor cap cop up
    obtain ⟨lane,rfl⟩ := atGrid
    have read := seed_read live
    have value := start_cells init m mcap up (3182+lane) (count_live live)
    have stored : channels (states 0) m (4*lane) up = view ((states 0).word m up) (3182+lane) := by
      unfold channels
      rw [Nat.mul_div_cancel_left _ (by decide)]
    rw [stored,value,←read.1,←read.2,←affine_amount]
    have hard_zero : hardAt 0 = seed := rfl
    simpa only [medium_zero,hard_zero] using seedBounds d _ m pos live mcap anchor cap
      (fun p hp => cop p (by simpa only [medium_zero] using hp)) up
  | succ i ih =>
    have earlier : ∀ j < i, update baseWord (states j) (group j) = some (states (j+1)) :=
      fun j hj => steps j (by omega)
    have old := ih (by omega) earlier
    have old' : ClampedBoundsOn (fun s => 4 ∣ s) Grid.Q n left top masterY (-672) base (medium i)
        (charge (i+1)) (level i) (channels (states i)) := by
      intro d s m grid dp live mcap anchor cap cop u
      rw [weight_same]
      exact old d s m grid dp live mcap anchor cap cop u
    obtain ⟨c₁,c₂,_,h₁,h₂,columns⟩ := transition_data (i:=i) (steps i (by omega))
    have beforeOK : HardBounds Grid.Q n left top (base∪medium i) (hardAt i) := by
      rw [joined,stream_level]
      exact hard_sound_of_errors errors large row left (i:=i) (by omega)
    have afterOK : HardBounds Grid.Q n left top (base∪(medium i∪block i)) (hardAt (i+1)) := by
      rw [medium_succ, joined, stream_level]
      exact hard_sound_of_errors errors large row left bound
    have cert : GroupCertificate Grid.Q top (block i) (group i) 1 := by
      simpa only [block,stream_level] using group_certificate_of_errors errors (i:=i) (by omega)
    have dis : Disjoint (base∪medium i) (block i) := by
      rw [joined,block]
      exact bucket_disjoint.symm
    have beforeRead (k : ℕ) (live : 4*k ≤ top) := hard_read init earlier live
    have oldWeight (q : ℕ) (hq : q∈medium i) : 0 ≤ charge (i+1) q ∧
        charge (i+1) q ≤ (level (i+1):ℤ)-672 := by
      have newmem : q ∈ medium (i+1) := by rw [← medium_succ]; exact mem_union_left _ hq
      have h := charge_bounds newmem
      have vmin : 2048 ≤ level (i+1) := level_mono (Nat.zero_le _)
      exact ⟨h.1, by simpa only [rebate,stream_level,Nat.cast_sub (by omega : 672 ≤ level (i+1)),
        Int.cast_natCast,Nat.cast_ofNat] using h.2.2⟩
    have newWeight (q : ℕ) (hq : q∈block i) : charge (i+1) q=(level (i+1):ℤ)-672 := by
      have vmin : 2048 ≤ level (i+1) := level_mono (Nat.zero_le _)
      simpa only [rebate,stream_level,Nat.cast_sub (by omega : 672 ≤ level (i+1)),Int.cast_natCast,Nat.cast_ofNat]
        using charge_block hq
    intro d s m atGrid pos live mcap anchor cap cop up
    obtain ⟨lane,rfl⟩ := atGrid
    rw [← medium_succ] at cop ⊢
    have stored : channels (states (i+1)) m (4*lane) up =
        view ((states (i+1)).word m up) (3182+lane) := by
      unfold channels
      rw [Nat.mul_div_cancel_left _ (by decide)]
    have words := Expr.run_get _ _ (count_live live) (coords_get (count_live live)) (columns m mcap up)
    rw [stored,words]
    apply rule_sound cert (fun q h => (Nat.mem_primesBelow.mp ((joined i) ▸ h)).2)
      dis oldWeight newWeight old' baseOK beforeOK afterOK
      (seed_read live) (hard_read init steps live) beforeRead h₁ h₂ pos live anchor cap cop mcap up

end
end OppermannP2.HalfJoint.FirstClamped.Refined

namespace OppermannP2.HalfJoint.FirstClamped.Refined

noncomputable section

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
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 14000
local instance : Joint.Packed.Stream.Layout := Joint.Packed.Refined.layout

theorem bounded_quote_of_errors (errors : GroupErrorBound) {n left p : ℕ} (large : 511 ≤ n)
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
    exact hard_sound_of_errors errors large row left index
  have state : ClampedBoundsOn (fun s => 4 ∣ s) Grid.Q n left top masterY (-672)
      (2^16:ℕ).primesBelow (medium i) (charge i) (level i) (channels (snapshot i)) := by
    rw [←base_set]
    exact state_sound_of_errors errors large row left init index steps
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

theorem holdsAt_with_prices_of_errors (errors : GroupErrorBound) (prefixError : HalfGreaves.MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore low 13128 n) (checked : RefinedQuotes.check 2048 10744 = true) : HoldsAt n := by
  apply FirstRefinedPrices.holdsAt_of_checked_quotes_of_prefix prefixError row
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
  exact bounded_quote_of_errors (left:=left) errors large row prime rough last (RefinedQuotes.check_cover checked lo hi)

end
end OppermannP2.HalfJoint.FirstClamped.Refined

namespace OppermannP2.HalfJoint.FirstClamped.Refined

noncomputable section

open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)

theorem certified_of_errors (errors : GroupErrorBound) (prefixError : HalfGreaves.MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 13000 13128 n) : HoldsAt n :=
  holdsAt_with_prices_of_errors errors prefixError row RefinedQuotes.checked_2048_10744

end
end OppermannP2.HalfJoint.FirstClamped.Refined

#print axioms OppermannP2.HalfJoint.FirstClamped.Refined.certified_of_errors
