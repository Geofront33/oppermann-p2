import CoupledRoute
import FirstHitEnvelopes
import AuditSpacedSixSeed
import PromotedCountBound
import OppermannP2.Analytic.ReciprocalVerifiedCore

/-! From a certified sparse frame and a paid fee to a physical half-window
quote. This route uses no release marked checkpoint or quote bank. -/

namespace OppermannP2.CoupledSingleton.Route

open Finset LegendreP2 FiniteSieve
open LegendreP2.Cutpoints (edge)
open LegendreP2.Greaves (score)
open LegendreP2.Joint (linear)
open LegendreP2.MarkBuckets (bucket)
open HalfJoint HalfTerminalFive HalfTerminalQuadratic HalfTerminalQuadratic.Shared
open HalfJoint.ImplicitGroups (MassEdgeBound)
open HalfGreaves.Recurrence (multiples hardWeight)
open SievePointwise (halfSupport)
open private lt_edge from LegendreP2.JointWindow
open private rough_support from OppermannP2.HalfJointFee

noncomputable section

set_option exponentiation.threshold 45000

abbrev physicalAddress (b : Budget) (k : ℕ) : ℕ := feeAddress (b.lo-1) k 0

def rawOffer (b : Budget) (f : Frame) (i k : ℕ) : ℤ :=
  let s := physicalAddress b k
  if i=0 then (((b.hi-400:ℕ):ℤ)-k)*f.hard.pos s
  else f.mark.pos (round32 s) + ((b.hi-b.lo+(round32 s-s):ℕ):ℤ)*f.hard.pos s

def PaidAddresses (b : Budget) (frames : ℕ→Frame) (last : ℕ) (fee : ℕ→ℕ) : Prop :=
  ∀ k, 1792≤k → k<b.hi-400 →
    ∃ i≤last, Restart.level 128 i≤k ∧ 2*Restart.level 128 i+(b.hi-400)≤2*b.hi ∧
      rawOffer b (frames i) i k ≤ (((b.hi-400)*fee k:ℕ):ℤ)

def RowGeometry (b : Budget) : Prop :=
  4992≤b.lo ∧ b.lo≤b.hi ∧ b.hi≤b.lo+128 ∧ b.hi≤33536

theorem ready_geometry {b : Budget} (ready : Restart.ready b) : RowGeometry b :=
  ⟨ready.1, ready.2.1, ready.2.2.1, ready.2.2.2.1.trans (by decide)⟩

private theorem prime_address_live {b : Budget} (ready : RowGeometry b) {k : ℕ}
    (live : k<b.hi-400) : physicalAddress b k≤terminalHigh := by
  unfold physicalAddress feeAddress terminalHigh
  have lo := ready.1
  have short := ready.2.2.1
  have high := ready.2.2.2
  omega

private theorem address_shift {b : Budget} (ready : RowGeometry b) (k : ℕ) {t : ℕ}
    (later : physicalAddress b k≤t) :
    ((b.hi-400:ℕ):ℤ)-k-anchor center t = ((b.hi-b.lo+(t-physicalAddress b k):ℕ):ℤ) := by
  have lo := ready.1
  have order := ready.2.1
  have high := ready.2.2.2
  have cut : 400≤b.hi := by omega
  have offset : b.lo-1≤33536 := by omega
  have low : 1≤b.lo := by omega
  unfold anchor center
  rw [Int.natCast_add, Int.natCast_sub order, Int.natCast_sub later, Int.natCast_sub cut]
  unfold physicalAddress feeAddress
  push_cast [Nat.cast_sub offset, Nat.cast_sub low]
  ring

private theorem finite_base : base=(2^14:ℕ).primesBelow := by
  rw [base, Layout.prior, Restart.endpoint128]

/-- All read arithmetic is at the actual modulus address. In the initial
frame the nonnegative physical residual uses just the hard column. -/
theorem offer_with_geometry {n A : ℕ} {b : Budget} {f : Frame} {i p : ℕ}
    (ready : RowGeometry b) (mass : MassEdgeBound)
    (state : f.Sound kept32 Grid.Q n A (b.lo-1) center (cap i) base (selectedAt i) (priceAt i))
    (prime : p.Prime) (cut : 2^14≤p) (before : Restart.level 128 i ≤ smallScore p)
    (live : smallScore p<b.hi-400) :
    signed Grid.Q n A p
      (jointWeight n A ((2^14:ℕ).primesBelow) (selectedAt i) (priceAt i)
        (((b.hi-400:ℕ):ℝ)-smallScore p)) true ≤ rawOffer b f i (smallScore p) := by
  let k := smallScore p
  let s := physicalAddress b k
  have scope : s≤terminalHigh := prime_address_live ready live
  have alloc : k+1 ≤ s-(33536-(b.lo-1)) := by unfold s physicalAddress feeAddress; omega
  have pEdge : edge (Restart.level 128 i) ≤ (p:ℝ) :=
    le_of_not_gt (mt (BuchstabTwoCut.score_lt_edge prime).mpr (not_lt_of_ge before))
  have marks := Restart.marks (origin:=128) (trim:=400) (i:=i) (by decide) mass
  have cell : TerminalCell (b.lo-1) (base∪selectedAt i) p s := by
    refine ⟨prime.pos, scope, by unfold s physicalAddress feeAddress; omega,
      Nat.lt_log2_self.le.trans (Nat.pow_le_pow_right (by decide) alloc), ?_⟩
    intro q member
    rcases mem_union.mp member with small | newer
    · rw [finite_base] at small
      obtain ⟨lt, pr⟩ := Nat.mem_primesBelow.mp small
      exact (Nat.coprime_primes prime pr).mpr (ne_of_gt (lt.trans_le cut))
    · have q := marks q newer
      have earlier := (lt_edge q.1 _).mp q.2.1
      exact (Nat.coprime_primes prime q.1).mpr (ne_of_gt (by exact_mod_cast earlier.trans_le pEdge))
  have ⟨⟨pos,neg⟩, _, _⟩ := state cell
  by_cases initial : i=0
  · subst i
    have ordinary : hardMass Grid.Q n A p ((2^14:ℕ).primesBelow) ≤ f.hard.pos s := by
      simpa only [finite_base, selectedAt, Restart.selected, union_empty] using pos
    have nonnegative : (0:ℝ)≤((b.hi-400:ℕ):ℝ)-k := sub_nonneg.mpr (by exact_mod_cast live.le)
    simp only [rawOffer, ite_true, selectedAt, Restart.selected, signed_empty, Int.cast_mul,
      Int.cast_sub, Int.cast_natCast]
    exact mul_le_mul_of_nonneg_left ordinary nonnegative
  · have rounded := round32_valid s scope
    have observed := rounded_mark_read center ((((b.hi-400:ℕ):ℤ)-k)) true f.hard f.mark
      cell rounded.1 rounded.2.1 (fun c => (state c).2.2 true rounded.2.2) pos neg
    have translate := address_shift ready k rounded.1
    simp only [ite_true, translate, linear, ite_eq_left (Int.natCast_nonneg _)] at observed
    simpa only [finite_base, Int.cast_sub, Int.cast_natCast, rawOffer, ite_eq_right initial, Table.atSign,
      ite_true, s, k] using observed

theorem offer_sound {n A : ℕ} {b : Budget} {f : Frame} {i p : ℕ}
    (ready : Restart.ready b) (mass : MassEdgeBound)
    (state : f.Sound kept32 Grid.Q n A (b.lo-1) center (cap i) base (selectedAt i) (priceAt i))
    (prime : p.Prime) (cut : 2^14≤p) (before : Restart.level 128 i ≤ smallScore p)
    (live : smallScore p<b.hi-400) :
    signed Grid.Q n A p
      (jointWeight n A ((2^14:ℕ).primesBelow) (selectedAt i) (priceAt i)
        (((b.hi-400:ℕ):ℝ)-smallScore p)) true ≤ rawOffer b f i (smallScore p) :=
  offer_with_geometry (ready_geometry ready) mass state prime cut before live

theorem paid_address_with_geometry {n A i p : ℕ} {b : Budget} {frame : Frame} {fee : ℕ→ℕ}
    (ready : RowGeometry b) (mass : MassEdgeBound)
    (state : frame.Sound kept32 Grid.Q n A (b.lo-1) center (cap i) base (selectedAt i) (priceAt i))
    (prime : p.Prime) (cut : 2^14≤p) (lastPrime : (p:ℝ)<edge (b.hi-400:ℕ))
    (before : Restart.level 128 i ≤ smallScore p) (room : 2*Restart.level 128 i+(b.hi-400)≤2*b.hi)
    (word : rawOffer b frame i (smallScore p) ≤ (((b.hi-400)*fee (smallScore p):ℕ):ℤ)) :
    (p:ℝ)*((Grid.Q:ℝ)/HalfJoint.width n)*localFee n A p (2^14:ℕ) (2*b.hi:ℕ) (b.hi-400:ℕ)/(b.hi-400:ℕ) ≤
      fee (smallScore p) := by
  have upper := (BuchstabTwoCut.score_lt_edge prime).mpr lastPrime
  have priceRead : (rawOffer b frame i (smallScore p):ℝ) ≤
      ((b.hi-400:ℕ):ℝ)*fee (smallScore p) := by exact_mod_cast word
  have bound := (offer_with_geometry ready mass state prime cut before upper).trans priceRead
  have lo := ready.1
  have order := ready.2.1
  have rebate : (((2*b.hi:ℕ):ℝ))-2*(b.hi-400:ℕ) = 800 := by
    push_cast [Nat.cast_sub (show 400≤b.hi by omega)]
    ring
  have rough : (((2*b.hi:ℕ):ℝ))-2*(b.hi-400:ℕ) ≤ score ((2^14:ℕ):ℝ) := by
    rw [rebate, Nat.cast_pow, Nat.cast_ofNat, HalfGreaves.score_pow_two]
    norm_num
  refine FirstHitEnvelopes.physical_fee_from_signed_bound (by decide) (by omega)
    prime lastPrime before room rough ?_ bound
  intro q hq
  obtain ⟨pr, before, price, _⟩ := Restart.marks (origin:=128) (trim:=400) (i:=i) (by decide) mass q hq
  refine ⟨pr, before, ?_⟩
  rw [rebate]
  simpa using price

theorem paid_address {n A i p : ℕ} {b : Budget} {frame : Frame} {fee : ℕ→ℕ}
    (ready : Restart.ready b) (mass : MassEdgeBound)
    (state : frame.Sound kept32 Grid.Q n A (b.lo-1) center (cap i) base (selectedAt i) (priceAt i))
    (prime : p.Prime) (cut : 2^14≤p) (lastPrime : (p:ℝ)<edge (b.hi-400:ℕ))
    (before : Restart.level 128 i ≤ smallScore p) (room : 2*Restart.level 128 i+(b.hi-400)≤2*b.hi)
    (word : rawOffer b frame i (smallScore p) ≤ (((b.hi-400)*fee (smallScore p):ℕ):ℤ)) :
    (p:ℝ)*((Grid.Q:ℝ)/HalfJoint.width n)*localFee n A p (2^14:ℕ) (2*b.hi:ℕ) (b.hi-400:ℕ)/(b.hi-400:ℕ) ≤
      fee (smallScore p) :=
  paid_address_with_geometry (ready_geometry ready) mass state prime cut lastPrime before room word

theorem paid_quote_with_geometry {n A last : ℕ} {b : Budget} {frames : ℕ→Frame} {fee : ℕ→ℕ}
    (ready : RowGeometry b) (mass : MassEdgeBound)
    (state : ∀ i≤last, (frames i).Sound kept32 Grid.Q n A (b.lo-1) center (cap i) base
      (selectedAt i) (priceAt i))
    (paid : PaidAddresses b frames last fee) {p : ℕ} (prime : p.Prime) (cut : 2^14≤p)
    (lastPrime : (p:ℝ)<edge (b.hi-400:ℕ)) :
    (p:ℝ)*((Grid.Q:ℝ)/HalfJoint.width n)*localFee n A p (2^14:ℕ) (2*b.hi:ℕ) (b.hi-400:ℕ)/(b.hi-400:ℕ) ≤
      fee (smallScore p) := by
  have lower : 1792 ≤ smallScore p := (Nat.le_log2 (pow_ne_zero 128 prime.ne_zero)).mpr (by
    have power := Nat.pow_le_pow_left cut 128
    rwa [←pow_mul] at power)
  have upper := (BuchstabTwoCut.score_lt_edge prime).mpr lastPrime
  obtain ⟨i, present, before, room, word⟩ := paid (smallScore p) lower upper
  exact paid_address_with_geometry ready mass (state i present) prime cut lastPrime before room word

theorem paid_quote {n A last : ℕ} {b : Budget} {frames : ℕ→Frame} {fee : ℕ→ℕ}
    (ready : Restart.ready b) (mass : MassEdgeBound)
    (state : ∀ i≤last, (frames i).Sound kept32 Grid.Q n A (b.lo-1) center (cap i) base
      (selectedAt i) (priceAt i))
    (paid : PaidAddresses b frames last fee) {p : ℕ} (prime : p.Prime) (cut : 2^14≤p)
    (lastPrime : (p:ℝ)<edge (b.hi-400:ℕ)) :
    (p:ℝ)*((Grid.Q:ℝ)/HalfJoint.width n)*localFee n A p (2^14:ℕ) (2*b.hi:ℕ) (b.hi-400:ℕ)/(b.hi-400:ℕ) ≤
      fee (smallScore p) :=
  paid_quote_with_geometry (ready_geometry ready) mass state paid prime cut lastPrime

/-- Funding for a row uses its own directed debit. The old debit need
not be large enough for a different marked sieve. -/
structure RowFunding (b : Budget) (fee : ℕ→ℕ) (debit reserve : ℕ) : Prop where
  debit_read : (∑ p∈bucket 1792 (b.hi-400), (fee (smallScore p):ℝ)/p) ≤ debit
  room : debit+squareWordsOdd b.lo b.hi 14 (b.hi-400) Grid.Q+reserve ≤
    grossWord b.base b.hi (b.hi-400)
  positive : 0<reserve*(b.hi-400)
  density : 2*Grid.Q*(b.hi-1200) ≤ 3421467*reserve*(b.hi-400)

abbrev ordinarySeed := HardColumns.table PromotedCutoff.checkpoint

def VerifiedFrames (frames : ℕ→Frame) (last : ℕ) : Prop :=
  ∀ {n A lower : ℕ}, MassEdgeBound →
    (∀ {d s}, TerminalCell lower base d s →
      hardMass Grid.Q n A d base ≤ ordinarySeed.pos s ∧ -hardMass Grid.Q n A d base ≤ ordinarySeed.neg s) →
      ∀ i≤last, (frames i).Sound kept32 Grid.Q n A lower center (cap i) base (selectedAt i) (priceAt i)

theorem geometric_row_count {n last debit reserve : ℕ} {b : Budget} {frames : ℕ→Frame} {fee : ℕ→ℕ}
    (valid : RowGeometry b) (baseRead : (b.base:ℤ) ≤ -ordinarySeed.neg (33536-(b.lo-1)))
    (within : InFiniteScore b.lo b.hi n) (trace : VerifiedFrames frames last)
    (paid : PaidAddresses b frames last fee) (fund : RowFunding b fee debit reserve) :
    TentCountAt 3421467 n := by
  obtain ⟨lower, ordered, short, high⟩ := valid
  have large : 511≤n := by
    by_contra! small
    have widthBound := Nat.pow_le_pow_left (show n+1 ≤ (2:ℕ)^9 by omega) 128
    rw [←pow_mul] at widthBound
    have firstBound : (2:ℕ)^4992 ≤ 2^b.lo := Nat.pow_le_pow_right (by decide) lower
    exact (not_le_of_gt (by decide : (2:ℕ)^1152 < 2^4992)) (firstBound.trans (within.1.trans widthBound))
  have widthScore : (2:ℕ)^(b.lo-1) ≤ (HalfJoint.width n)^128 := by
    exact_mod_cast half_length_score large (by omega : 1≤b.lo) within.1
  have mass : MassEdgeBound := verified_joint_mass_edge
  have seed {A d s : ℕ} (cell : TerminalCell (b.lo-1) ((2^14:ℕ).primesBelow) d s) :=
    PromotedCutoff.hard_sound (n:=n) (A:=A) (by omega) widthScore mass cell
  apply TentCountAt.of_scaled fund.positive fund.density
  have rebate : 3*(b.hi-400)-2*b.hi=b.hi-1200 := by omega
  rw [←rebate]
  refine scaled_counts_of_row_words_odd (Y:=b.hi-400) (base:=b.base) (marks:=debit) (bits:=14)
    large (by omega) short (by decide) (by omega) (by omega) (by omega) (by omega) within ?_ ?_ fund.room
  · intro A _
    have one : TerminalCell (b.lo-1) ((2^14:ℕ).primesBelow) 1 (33536-(b.lo-1)) :=
      ⟨by decide,(Nat.sub_le ..).trans (by decide),le_rfl,by simp,fun _ _ => Nat.coprime_one_left _⟩
    have quota : (b.base:ℝ) ≤ -(ordinarySeed.neg (33536-(b.lo-1)):ℝ) := by exact_mod_cast baseRead
    have real := quota.trans (neg_le.mp (seed (A:=A) one).2)
    rw [show (2:ℝ)^14=((2^14:ℕ):ℝ) by norm_num,rough_support,sum_filter]
    simpa [hardMass,signed,sign,multiples,hardWeight,div_eq_mul_inv] using real
  · intro A _
    refine (marked_readout_prime_sum_at_bits (bits:=14) fee
      (fun _ hm => (Nat.zero_le A).trans_lt (SievePointwise.mem_halfSupport.mp hm).1.1) ?_).trans fund.debit_read
    intro p prime cut lastPrime
    refine paid_quote_with_geometry ⟨lower, ordered, short, high⟩ mass ?_ paid prime cut lastPrime
    intro i live
    have start {d s : ℕ} (cell : TerminalCell (b.lo-1) base d s) :
        hardMass Grid.Q n A d base ≤ ordinarySeed.pos s ∧
        -hardMass Grid.Q n A d base ≤ ordinarySeed.neg s := by
      rw [finite_base] at cell ⊢
      exact seed cell
    intro d s cell
    exact trace mass start i live cell

theorem row_count_of_frames {n last debit reserve : ℕ} {b : Budget} {frames : ℕ→Frame} {fee : ℕ→ℕ}
    (member : b∈SpacedSixBudgets.budgets) (valid : Restart.ready b)
    (within : InFiniteScore b.lo b.hi n) (trace : VerifiedFrames frames last)
    (paid : PaidAddresses b frames last fee) (fund : RowFunding b fee debit reserve) :
    TentCountAt 3421467 n :=
  geometric_row_count (ready_geometry valid) (SpacedSixBudgets.base_covered member) within trace paid fund

theorem row_count {n last debit reserve : ℕ} {b : Budget} {frames : ℕ→Frame} {fee : ℕ→ℕ}
    (member : b∈SpacedSixBudgets.budgets) (valid : Restart.ready b)
    (within : InFiniteScore b.lo b.hi n) (replay : Replay ordinarySeed frames last)
    (paid : PaidAddresses b frames last fee) (fund : RowFunding b fee debit reserve) :
    TentCountAt 3421467 n :=
  row_count_of_frames member valid within
    (fun mass seed i live => replay.sound mass seed i live) paid fund

theorem counts_of_verified_frames {n last : ℕ} {frames : ℕ→Frame}
    (band : InFiniteScore 4992 31296 n) (trace : VerifiedFrames frames last)
    (rows : ∀ b∈SpacedSixBudgets.budgets, ∃ fee debit reserve,
      PaidAddresses b frames last fee ∧ RowFunding b fee debit reserve) : TentCountAt 3421467 n := by
  obtain ⟨b, member, valid, within⟩ := Restart.hit (by decide) SpacedSixBudgets.coverage band
  obtain ⟨fee, debit, reserve, paid, fund⟩ := rows b member
  exact row_count_of_frames member valid within trace paid fund

/-- Coverage of the finite middle segment from a single sparse replay
and its directed prime-mass receipts. -/
theorem counts_of_rows {n last : ℕ} {frames : ℕ→Frame}
    (band : InFiniteScore 4992 31296 n) (replay : Replay ordinarySeed frames last)
    (rows : ∀ b∈SpacedSixBudgets.budgets, ∃ fee debit reserve,
      PaidAddresses b frames last fee ∧ RowFunding b fee debit reserve) : TentCountAt 3421467 n := by
  exact counts_of_verified_frames band (fun mass seed i live => replay.sound mass seed i live) rows

#print axioms offer_sound
#print axioms paid_quote
#print axioms geometric_row_count
#print axioms counts_of_rows

end
end OppermannP2.CoupledSingleton.Route
