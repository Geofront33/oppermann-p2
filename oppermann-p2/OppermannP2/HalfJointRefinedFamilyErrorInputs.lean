import OppermannP2.HalfJointFirstRefinedErrorInputs
import OppermannP2.HalfJointRefinedFamilyRow

/-! Generic refined rows from their verified physical words and reciprocal bounds. -/

namespace OppermannP2.HalfJoint.RefinedFamily

noncomputable section

open LegendreP2 FiniteSieve
open LegendreP2.Greaves (slice strideTable fold_slice GroupCertificate)
open LegendreP2.Greaves.First (prior cell_certificate)
open LegendreP2.Greaves.Wheel.Full.PackedSeed (rowSeed)
open LegendreP2.FiniteSieve.Packed (Pair)
open LegendreP2.FiniteSieve.Simd (Agrees words)
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.Joint.Packed (State start update)
open LegendreP2.MarkBuckets (bucket)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (masterSeed baseWord seedAt level group level_mono packed_agrees
  GroupErrorBound)
open private seed_groups from OppermannP2.HalfJointFirstClampedRefinedSeed
open private absolute_seed from OppermannP2.HalfJointFirstClampedRefinedTables
open private initial_prior from OppermannP2.HalfJointHard
open private fromBase_slice from LegendreP2.JointStreamFlow
set_option Elab.async false
set_option maxRecDepth 20000
local instance : Joint.Packed.Stream.Layout := Joint.Packed.Refined.layout

theorem group_certificate_of_errors (G : Geometry) (errors : GroupErrorBound) {i : ℕ} (bound : i < 372) :
    GroupCertificate Grid.Q G.top (bucket (level i) (level (i+1))) (group i) 1 := by
  unfold group Joint.Packed.Refined.group
  split_ifs with early bank
  · apply cell_certificate <;> unfold level Joint.Packed.Refined.level <;> split_ifs <;> omega
  · have eq1 : Joint.PrimeSegments.scoreAt (i-192) = level i := by
      unfold Joint.PrimeSegments.scoreAt level Joint.Packed.Refined.level
      split_ifs <;> omega
    have eq2 : Joint.PrimeSegments.scoreAt (i-192+1) = level (i+1) := by
      unfold Joint.PrimeSegments.scoreAt level Joint.Packed.Refined.level
      split_ifs <;> omega
    simpa only [eq1,eq2] using Joint.PrimeSegments.group_certificate (i-192) (by omega) G.top
  · have cert := HalfGreaves.analytic_certificate_of_error (Q:=Grid.Q)
      (top:=Joint.Packed.stop) (a:=level i) (b:=level (i+1)) (by decide)
      (by unfold level Joint.Packed.Refined.level; split_ifs <;> omega)
      (level_mono (Nat.le_succ i))
      (by unfold level Joint.Packed.Refined.level; split_ifs <;> omega)
      (errors i (by omega) (by omega))
    have fit : G.top ≤ Joint.Packed.stop := by unfold Geometry.top Joint.Packed.stop; omega
    exact ⟨cert.score_pos,fun t => cert.full (t.trans fit),cert.primes,
      cert.scored,fun j hj => cert.enclosure j (hj.trans fit)⟩

theorem hard_sound_of_errors (G : Geometry) (errors : GroupErrorBound) {n hi : ℕ} (large : 511 ≤ n)
    (row : InFiniteScore G.low hi n) (left : ℕ) {i : ℕ} (bound : i ≤ 372) :
    HardBounds Grid.Q n left G.top (prior (level i)) (hardAt G i) := by
  induction i with
  | zero => rw [hardAt_zero]; exact seed_sound G large row left
  | succ i ih =>
    have extent : G.masterLow+639=G.top := by
      unfold Geometry.masterLow Geometry.top Geometry.shift
      have := G.inside
      omega
    have transition : hardAt G (i+1) = step Grid.Q G.top (group i) (hardAt G i) := by
      unfold hardAt
      rw [Joint.Packed.Stream.fromBase,extent]
      rfl
    rw [transition]
    exact hard_step (level_mono (Nat.le_succ i)) (group_certificate_of_errors G errors (by omega)) (ih (by omega))

end
end OppermannP2.HalfJoint.RefinedFamily

namespace OppermannP2.HalfJoint.RefinedFamily

noncomputable section

open Finset LegendreP2 FiniteSieve
open OppermannP2.HalfJoint.FirstClamped.Refined (level group level_mono baseWord scalar_term_eq GroupErrorBound)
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
open private offer_sound weight_same from OppermannP2.HalfJointFirstClampedRefinedSound
open LegendreP2.Joint.Packed (base)
open LegendreP2.Joint.Packed.Stream (medium block charge joined medium_succ medium_zero
  charge_old charge_block charge_bounds)
open LegendreP2.Joint.Packed.Refined (stream_level)

theorem state_sound_of_errors (G : Geometry) (errors : GroupErrorBound) {n hi : ℕ} (large : 511 ≤ n)
    (row : InFiniteScore G.low hi n) (left : ℕ) {states : ℕ → State}
    (init : start baseWord = some (states 0)) {i : ℕ} (bound : i ≤ 372)
    (steps : ∀ j < i, update baseWord (states j) (group j) = some (states (j+1))) :
    ClampedBoundsOn (fun s => 4 ∣ s) Grid.Q n left G.top G.masterY (-672) base (medium i)
      (charge i) (level i) (channels G (states i)) := by
  have baseOK : HardBounds Grid.Q n left G.top base (hardAt G 0) :=
    hard_sound_of_errors G errors large row left (i:=0) (by decide)
  induction i with
  | zero =>
    have seedBounds := clamped_start (Y:=G.masterY) (-672) base (charge 0) (level 0) baseOK
    intro d s m atGrid pos live mcap anchor cap cop up
    obtain ⟨lane,rfl⟩ := atGrid
    have read := seed_read G live
    have value := start_cells init m mcap up (G.offset+lane) (count_live G live)
    have stored : channels G (states 0) m (4*lane) up = view ((states 0).word m up) (G.offset+lane) := by
      unfold channels
      rw [Nat.mul_div_cancel_left _ (by decide)]
    rw [stored,value,←read.1,←read.2,←affine_amount G]
    have hard_zero := hardAt_zero G
    simpa only [medium_zero,hard_zero] using seedBounds d _ m pos live mcap anchor cap
      (fun p hp => cop p (by simpa only [medium_zero] using hp)) up
  | succ i ih =>
    have earlier : ∀ j < i, update baseWord (states j) (group j) = some (states (j+1)) :=
      fun j hj => steps j (by omega)
    have old := ih (by omega) earlier
    have old' : ClampedBoundsOn (fun s => 4 ∣ s) Grid.Q n left G.top G.masterY (-672) base (medium i)
        (charge (i+1)) (level i) (channels G (states i)) := by
      intro d s m grid dp live mcap anchor cap cop u
      rw [weight_same]
      exact old d s m grid dp live mcap anchor cap cop u
    obtain ⟨c₁,c₂,_,h₁,h₂,columns⟩ := transition_data (i:=i) (steps i (by omega))
    have beforeOK : HardBounds Grid.Q n left G.top (base∪medium i) (hardAt G i) := by
      rw [joined,stream_level]
      exact hard_sound_of_errors G errors large row left (i:=i) (by omega)
    have afterOK : HardBounds Grid.Q n left G.top (base∪(medium i∪block i)) (hardAt G (i+1)) := by
      rw [medium_succ, joined, stream_level]
      exact hard_sound_of_errors G errors large row left bound
    have cert : GroupCertificate Grid.Q G.top (block i) (group i) 1 := by
      simpa only [block,stream_level] using group_certificate_of_errors G errors (i:=i) (by omega)
    have dis : Disjoint (base∪medium i) (block i) := by
      rw [joined,block]
      exact bucket_disjoint.symm
    have beforeRead (k : ℕ) (live : 4*k ≤ G.top) := hard_read G init earlier live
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
    have stored : channels G (states (i+1)) m (4*lane) up =
        view ((states (i+1)).word m up) (G.offset+lane) := by
      unfold channels
      rw [Nat.mul_div_cancel_left _ (by decide)]
    have words := Expr.run_get _ _ (count_live G live) (coords_get (count_live G live)) (columns m mcap up)
    rw [stored,words]
    have readBase : (hardAt G 0).pos (4*lane)=digit baseWord.a (G.offset+lane) ∧
        (hardAt G 0).neg (4*lane)= -(digit baseWord.b (G.offset+lane):ℤ) := by
      rw [hardAt_zero]
      exact seed_read G live
    exact rule_sound G (baseW:=baseWord) cert (fun q h => (Nat.mem_primesBelow.mp ((joined i) ▸ h)).2)
      dis oldWeight newWeight old' baseOK beforeOK afterOK
      readBase (hard_read G init steps live) beforeRead h₁ h₂ pos live anchor cap cop mcap up

end
end OppermannP2.HalfJoint.RefinedFamily

namespace OppermannP2.HalfJoint.RefinedFamily

noncomputable section

open Finset LegendreP2 FiniteSieve
open LegendreP2.Cutpoints (edge)
open LegendreP2.Greaves (score)
open LegendreP2.Greaves.First (prior)
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.Joint.Packed (State start update amount view base)
open LegendreP2.Joint.Packed.Stream (medium charge charge_bounds joined)
open LegendreP2.Joint.Packed.Refined (snapshot next start_ok stream_level level group)
open LegendreP2.DyadicPrimeMass (Theta4)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord GroupErrorBound)
open ExplicitPrimeEstimates (ThetaRoot)
open private base_set from LegendreP2.JointStreamAffine
open private edge_mono from LegendreP2.Cutpoints
set_option Elab.async false
set_option maxRecDepth 25000
set_option maxHeartbeats 1400000
local instance : Joint.Packed.Stream.Layout := Joint.Packed.Refined.layout

theorem bounded_quote_of_errors (G : Geometry) (errors : GroupErrorBound) {n hi left p : ℕ} {picked price : ℕ→ℕ}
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
    exact hard_sound_of_errors G errors large row left (i:=i) index
  have state : ClampedBoundsOn (fun s => 4 ∣ s) Grid.Q n left G.top G.masterY (-672)
      (2^16:ℕ).primesBelow (medium i) (charge i) (level i) (channels G (snapshot i)) := by
    rw [←base_set]
    exact state_sound_of_errors G errors large row left (states:=snapshot) init (i:=i) index steps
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

theorem holdsAt_of_prices_of_errors (G : Geometry) (errors : GroupErrorBound) (prefixError : HalfGreaves.MarkPrefixBound) {n hi roughWord marks : ℕ}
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
    exact bounded_quote_of_errors G (n:=n) (hi:=hi) (left:=left) (p:=p) (picked:=picked) (price:=price)
      errors large widthBound hY row prime rough last cert
  have debit := marked_readout_of_prefix prefixError (bits:=16) (Y:=height hi) (J:=2*hi) (Q:=Grid.Q)
    (by decide) hY inside price fees
  rw [marksChecked] at debit
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using debit

end
end OppermannP2.HalfJoint.RefinedFamily

#print axioms OppermannP2.HalfJoint.RefinedFamily.holdsAt_of_prices_of_errors
