import OppermannP2.HalfJointRefinedFamilySound
import OppermannP2.HalfJointRefinedFamilyPrices

namespace OppermannP2.HalfJoint.RefinedFamily

open Finset LegendreP2 FiniteSieve
open LegendreP2.Cutpoints (edge)
open LegendreP2.Greaves (score)
open LegendreP2.Greaves.First (prior)
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.Joint.Packed (State start update amount view base)
open LegendreP2.Joint.Packed.Stream (medium charge charge_bounds joined)
open LegendreP2.Joint.Packed.Refined (snapshot next start_ok stream_level level group)
open LegendreP2.DyadicPrimeMass (Theta4)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)
open ExplicitPrimeEstimates (ThetaRoot)
open private base_set from LegendreP2.JointStreamAffine
open private edge_mono from LegendreP2.Cutpoints

noncomputable section

set_option Elab.async false
set_option maxRecDepth 25000
set_option maxHeartbeats 1400000

local instance : Joint.Packed.Stream.Layout := Joint.Packed.Refined.layout

theorem cap_eq (G : Geometry) {states : ℕ → State} (init : start baseWord = some (states 0))
    {i lane k Y : ℕ} (steps : ∀ j < i, update baseWord (states j) (group j) = some (states (j+1)))
    (live : 4*lane ≤ G.top) :
    clampedRootFee Y G.masterY (-672) (hardAt G i) (channels G (states i)) (4*lane) k =
      Joint.Packed.Stream.cap (states i) Y k (G.offset+lane) := by
  obtain ⟨p,n⟩ := hard_read G init steps live
  unfold clampedRootFee Joint.Packed.Stream.cap channels
  rw [affine_amount G,p,n,Nat.mul_div_cancel_left _ (by decide)]
  rfl

theorem bounded_quote (G : Geometry) (root : ThetaRoot) {n hi left p : ℕ} {picked price : ℕ→ℕ}
    (large : 511 ≤ n) (widthBound : hi ≤ G.low+128) (hY : 2816 ≤ height hi)
    (row : InFiniteScore G.low hi n) (prime : p.Prime) (rough : 2^16 ≤ p)
    (last : (p:ℝ) < edge (height hi)) (cert : admissible G hi picked price (smallScore p)) :
    (p:ℝ)*((Grid.Q:ℝ)/width n)*localFee n left p (2^16) (2*hi:ℕ) (height hi)/height hi ≤
      price (smallScore p) := by
  let k := smallScore p
  let i := picked k
  let lane := (k+4)/4
  obtain ⟨index, lev, space, read⟩ := cert
  change i ≤ 372 at index
  change level i ≤ k at lev
  change 2*level i+height hi ≤ 2*hi at space
  have kt : k < height hi := (BuchstabTwoCut.score_lt_edge prime).mpr last
  have ht : G.top=G.low+511 := by
    have := G.inside
    unfold Geometry.top Geometry.low Geometry.shift
    omega
  have live : 4*lane ≤ G.top := by
    unfold lane height at *
    omega
  have placed : k+1 ≤ 4*lane := by unfold lane; omega
  have readAddress : address G k=G.offset+lane := rfl
  have init : start baseWord = some (snapshot 0) := start_ok
  have steps : ∀ j < i, update baseWord (snapshot j) (group j) = some (snapshot (j+1)) :=
    fun j hj => next j (by omega)
  have hard : HardBounds Grid.Q n left G.top ((2^16:ℕ).primesBelow∪medium i) (hardAt G i) := by
    rw [←base_set,joined,stream_level]
    exact hard_sound G root large row left (i:=i) index
  have state : ClampedBoundsOn (fun s => 4 ∣ s) Grid.Q n left G.top G.masterY (-672)
      (2^16:ℕ).primesBelow (medium i) (charge i) (level i) (channels G (snapshot i)) := by
    rw [←base_set]
    exact state_sound G root large row left (states:=snapshot) init (i:=i) index steps
  have below : edge k ≤ (p:ℝ) :=
    le_of_not_gt (mt (BuchstabTwoCut.score_lt_edge prime).mpr (lt_irrefl k))
  have hhi : 336 ≤ hi := by unfold height at hY; omega
  have heightR : (height hi:ℝ)=(hi:ℝ)-336 := by
    unfold height
    rw [Nat.cast_sub hhi,Nat.cast_ofNat]
  have heightI : (height hi:ℤ)=(hi:ℤ)-336 := by
    unfold height
    rw [Nat.cast_sub hhi,Nat.cast_ofNat]
  have adjustR : ((2*hi:ℕ):ℝ)-2*height hi=672 := by
    rw [heightR,Nat.cast_mul,Nat.cast_ofNat]
    ring
  have members (q : ℕ) (hq : q∈medium i) : q.Prime ∧ q<p ∧ score q<level i ∧
      score q-(((2*hi:ℕ):ℝ)-2*height hi) ≤ charge i q := by
    have h : q∈MarkBuckets.bucket 2048 (level i) := by
      simpa only [medium,stream_level] using hq
    obtain ⟨qp,_,qu⟩ := Joint.Packed.bucket_mem.mp h
    have small := qu.trans_le ((edge_mono (by exact_mod_cast lev : (level i:ℝ) ≤ k)).trans below)
    have real_score : score q < level i := (Joint.Packed.in_bucket_score h).2
    exact ⟨qp,by exact_mod_cast small,real_score,by
      simpa only [Joint.Packed.rebate,Nat.cast_ofNat,adjustR] using (charge_bounds hq).2.1⟩
  have billed : clampedRootFee (height hi) G.masterY (-672) (hardAt G i) (channels G (snapshot i))
      (4*lane) k ≤ (height hi:ℤ)*price k := by
    have atCap := cap_eq G init (Y:=height hi) (k:=k) steps live
    have atRaw := readout (by omega : i ≤ 386) (height hi) (address G k) k
    rw [readAddress] at atRaw
    exact (atCap.trans atRaw.symm).le.trans read
  have startScore : ((2*hi:ℕ):ℝ)-2*height hi ≤ score ((2^16:ℕ):ℝ) := by
    rw [adjustR,Nat.cast_pow,Nat.cast_ofNat,HalfGreaves.score_pow_two]
    norm_num
  have d_eq : (2:ℤ)*height hi-(2*hi:ℕ) = -672 := by
    rw [heightI,Nat.cast_mul,Nat.cast_ofNat]
    ring
  have state' : ClampedBoundsOn (fun s => 4 ∣ s) Grid.Q n left G.top G.masterY
      ((2:ℤ)*height hi-(2*hi:ℕ)) (2^16:ℕ).primesBelow (medium i) (charge i) (level i)
      (channels G (snapshot i)) := by rw [d_eq]; exact state
  have billed' : clampedRootFee (height hi) G.masterY ((2:ℤ)*height hi-(2*hi:ℕ)) (hardAt G i)
      (channels G (snapshot i)) (4*lane) k ≤ (height hi:ℤ)*price k := by rw [d_eq]; exact billed
  exact fee_at_clamped_address_on (grid:=fun s => 4 ∣ s)
    (Q:=Grid.Q) (n:=n) (left:=left) (z:=2^16) (Y:=height hi) (masterY:=G.masterY) (J:=2*hi)
    (top:=G.top) (level:=level i) (s:=4*lane) (f:=price k)
    (by decide) (by omega) prime rough last lev placed (dvd_mul_right _ _) live space
    startScore members hard state' billed'

theorem base_budget (G : Geometry) {n hi left roughWord : ℕ} (large : 511 ≤ n)
    (row : InFiniteScore G.low hi n) (checked : digit baseWord.b G.offset = roughWord) :
    (roughWord:ℝ) ≤ (Grid.Q:ℝ)/width n*
      ∑ m ∈ SievePointwise.halfSupport n left ((2:ℝ)^16), HalfGreaves.peakWeight n left m := by
  have tab : HardBounds Grid.Q n left G.top (2^16:ℕ).primesBelow (seed G) := by
    rw [←base_set]
    exact seed_sound G large row left
  have sound := HalfGreaves.Recurrence.base_readout (z:=((2^16:ℕ):ℝ)) (t:=seed G)
    (by simpa only [Nat.ceil_natCast,mul_one] using tab)
  have read := (seed_read G (lane:=0) (by omega)).2
  rw [Nat.mul_zero,Nat.add_zero,checked] at read
  rw [read,Int.cast_neg,Int.cast_natCast,neg_neg] at sound
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using sound

theorem holdsAt_of_prices (G : Geometry) (theta : Theta4) (root : ThetaRoot) {n hi roughWord marks : ℕ}
    {picked price : ℕ→ℕ} (large : 511 ≤ n) (loBig : 513 ≤ G.low)
    (widthBound : hi ≤ G.low+128) (hY : 2816 ≤ height hi)
    (row : InFiniteScore G.low hi n)
    (roughChecked : digit baseWord.b G.offset = roughWord)
    (marksChecked : markWord 16 (height hi) price=marks)
    (feesChecked : check G hi picked price 2048 (height hi-2048)=true)
    (margin : marks+squareWords G.low hi 16 (height hi) Grid.Q < grossWord roughWord hi (height hi)) : HoldsAt n := by
  have hY' : 0 < height hi := by omega
  have yLe : height hi ≤ hi := Nat.sub_le ..
  have lam : 2*hi ≤ 3*height hi := by unfold height at *; omega
  have compatible : 2*hi-2*height hi ≤ 128*16 := by unfold height at *; omega
  refine holdsAt_of_row_words (n:=n) (lo:=G.low) (hi:=hi) (bits:=16) (Y:=height hi)
    (Q:=Grid.Q) (base:=roughWord) (marks:=marks)
    large loBig widthBound (by decide) hY' yLe lam compatible row
    (fun left _ => base_budget G (left:=left) large row roughChecked) ?_ margin
  intro left _
  have inside (m : ℕ) (hm : m∈SievePointwise.halfSupport n left ((2^16:ℕ):ℝ)) : 0 < m :=
    (Nat.zero_le left).trans_lt (SievePointwise.mem_halfSupport.mp hm).1.1
  have fees (p : ℕ) (prime : p.Prime) (rough : 2^16 ≤ p) (last : (p:ℝ)<edge (height hi)) :
      (p:ℝ)*((Grid.Q:ℝ)/width n)*localFee n left p (2^16) (2*hi:ℕ) (height hi)/height hi ≤
        price (smallScore p) := by
    have lo : 2048 ≤ smallScore p := by
      by_contra! small
      have h := (BuchstabTwoCut.score_lt_edge prime).mp small
      have edge_eq : edge (2048:ℕ)=(2:ℝ)^16 := by
        unfold edge
        norm_num [show (2048:ℝ)/128=(16:ℕ) by norm_num,Real.rpow_natCast]
      rw [edge_eq] at h
      exact h.not_ge (by exact_mod_cast rough)
    have upper : smallScore p < height hi := (BuchstabTwoCut.score_lt_edge prime).mpr last
    have cert := check_cover feesChecked lo (by omega : smallScore p<2048+(height hi-2048))
    exact bounded_quote G (n:=n) (hi:=hi) (left:=left) (p:=p) (picked:=picked) (price:=price)
      root large widthBound hY row prime rough last cert
  have debit := marked_readout theta root (bits:=16) (Y:=height hi) (J:=2*hi) (Q:=Grid.Q)
    (by decide) hY inside price fees
  rw [marksChecked] at debit
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using debit

end
end OppermannP2.HalfJoint.RefinedFamily
