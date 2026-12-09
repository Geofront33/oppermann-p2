import RebasedReplay
import FirstHitEnvelopes

/-! A physical fee is bounded by a read from the same rebased table at
any row for which the chosen mark prefix has enough room. -/

namespace OppermannP2.HalfTerminalQuadratic.Rebased

open Finset LegendreP2 FiniteSieve
open LegendreP2.Cutpoints (edge)
open LegendreP2.Greaves (score)
open HalfJoint HalfTerminalFive HalfTerminalQuadratic.Shared
open HalfJoint.ImplicitGroups (MassEdgeBound)
open CoupledSingleton (Frame anchor)
open private lt_edge from LegendreP2.JointWindow

noncomputable section

set_option exponentiation.threshold 45000

structure FeeRow (reference trim lo hi : ℕ) : Prop where
  lower : 4992 ≤ lo
  ordered : lo ≤ hi
  short : hi ≤ lo+128
  upper : hi ≤ reference
  positive : trim < hi

def offerAddress (reference lo k : ℕ) : ℕ := reference+2-lo+k

def rawOffer (reference trim lo hi : ℕ) (f : Frame) (i k : ℕ) : ℤ :=
  let s := offerAddress reference lo k
  if i=0 then (((hi-trim:ℕ):ℤ)-k)*f.hard.pos s
  else f.mark.pos (round32 reference s) + ((hi-lo+(round32 reference s-s):ℕ):ℤ)*f.hard.pos s

private theorem address_shift {reference trim lo hi : ℕ} (row : FeeRow reference trim lo hi)
    (k : ℕ) {t : ℕ} (later : offerAddress reference lo k ≤ t) :
    ((hi-trim:ℕ):ℤ)-k-anchor (center reference trim) t =
      ((hi-lo+(t-offerAddress reference lo k):ℕ):ℤ) := by
  have baseRoom : lo ≤ reference+2 := by have := row.ordered; have := row.upper; omega
  have heightRoom := row.positive.le
  unfold anchor center
  push_cast [Nat.cast_sub row.ordered, Nat.cast_sub later, Nat.cast_sub heightRoom]
  unfold offerAddress
  push_cast [Nat.cast_sub baseRoom]
  ring

theorem offer_sound {reference trim lo hi n A i p : ℕ} {f : Frame}
    (row : FeeRow reference trim lo hi) (scale : 2*trim ≤ Layout.level 128)
    (mass : MassEdgeBound) (state : StageSound reference trim n A (lo-1) i f)
    (prime : p.Prime) (cut : 2^14 ≤ p) (before : Restart.level 128 i ≤ smallScore p)
    (live : smallScore p < hi-trim) :
    signed Grid.Q n A p
      (jointWeight n A ((2^14:ℕ).primesBelow) (selected i) (weight trim i)
        (((hi-trim:ℕ):ℝ)-smallScore p)) true ≤ rawOffer reference trim lo hi f i (smallScore p) := by
  let k := smallScore p
  let s := offerAddress reference lo k
  have scope : s ≤ reference+511 := by
    have ordered := row.ordered
    have upper := row.upper
    have := row.short
    unfold s offerAddress
    omega
  have alloc : k+1 ≤ s-(reference-(lo-1)) := by
    have := row.lower
    have := row.ordered
    have := row.upper
    unfold s offerAddress
    omega
  have pEdge : edge (Restart.level 128 i) ≤ (p:ℝ) :=
    le_of_not_gt (mt (BuchstabTwoCut.score_lt_edge prime).mpr (not_lt_of_ge before))
  have marks := Restart.marks (i:=i) scale mass
  have cell : Cell reference (lo-1) (base∪selected i) p s := by
    refine ⟨prime.pos, scope, by omega,
      Nat.lt_log2_self.le.trans (Nat.pow_le_pow_right (by decide) alloc), ?_⟩
    intro q member
    rcases mem_union.mp member with small | newer
    · rw [base_eq] at small
      obtain ⟨lt, pr⟩ := Nat.mem_primesBelow.mp small
      exact (Nat.coprime_primes prime pr).mpr (ne_of_gt (lt.trans_le cut))
    · have q := marks q newer
      have earlier := (lt_edge q.1 _).mp q.2.1
      exact (Nat.coprime_primes prime q.1).mpr (ne_of_gt (by exact_mod_cast earlier.trans_le pEdge))
  have ⟨⟨positive,negative⟩, _, _⟩ := state cell
  by_cases initial : i=0
  · subst i
    have ordinary : hardMass Grid.Q n A p ((2^14:ℕ).primesBelow) ≤ f.hard.pos s := by
      simpa only [base_eq, selected, Restart.selected, union_empty] using positive
    have residual : (0:ℝ) ≤ ((hi-trim:ℕ):ℝ)-k := sub_nonneg.mpr (by exact_mod_cast live.le)
    simp only [rawOffer, ite_true, selected, Restart.selected, signed_empty, Int.cast_mul,
      Int.cast_sub, Int.cast_natCast]
    exact mul_le_mul_of_nonneg_left ordinary residual
  · have rounded := round32_valid reference s scope
    have observed := signed_at_translated_word (weight trim i) true
      ((state (cell.later rounded.1 rounded.2.1)).2.2 true rounded.2.2) positive negative
      (target := (((hi-trim:ℕ):ℤ)-k))
    have translate := address_shift row k rounded.1
    simp only [ite_true, translate, Joint.linear, ite_eq_left (Int.natCast_nonneg _)] at observed
    simpa only [base_eq, Int.cast_sub, Int.cast_natCast, rawOffer, ite_eq_right initial,
      Table.atSign, ite_true, s, k] using observed

theorem paid_address {reference trim lo hi n A i p : ℕ} {f : Frame} {fee : ℕ→ℕ}
    (row : FeeRow reference trim lo hi) (scale : 2*trim ≤ Layout.level 128)
    (roughScale : 2*trim ≤ 1792) (mass : MassEdgeBound)
    (state : StageSound reference trim n A (lo-1) i f)
    (prime : p.Prime) (cut : 2^14 ≤ p) (last : (p:ℝ) < edge (hi-trim:ℕ))
    (before : Restart.level 128 i ≤ smallScore p) (space : 2*Restart.level 128 i+(hi-trim) ≤ 2*hi)
    (word : rawOffer reference trim lo hi f i (smallScore p) ≤ (((hi-trim)*fee (smallScore p):ℕ):ℤ)) :
    (p:ℝ)*((Grid.Q:ℝ)/width n)*localFee n A p (2^14:ℕ) (2*hi:ℕ) (hi-trim:ℕ)/(hi-trim:ℕ) ≤
      fee (smallScore p) := by
  have paid : (rawOffer reference trim lo hi f i (smallScore p):ℝ) ≤
      ((hi-trim:ℕ):ℝ)*fee (smallScore p) := by exact_mod_cast word
  have bound := (offer_sound row scale mass state prime cut before
    ((BuchstabTwoCut.score_lt_edge prime).mpr last)).trans paid
  have rebate : ((2*hi:ℕ):ℝ)-2*(hi-trim:ℕ) = ((2*trim:ℕ):ℝ) := by
    push_cast [Nat.cast_sub row.positive.le]
    ring
  have rough : ((2*hi:ℕ):ℝ)-2*(hi-trim:ℕ) ≤ score ((2^14:ℕ):ℝ) := by
    rw [rebate, Nat.cast_pow, Nat.cast_ofNat, HalfGreaves.score_pow_two]
    exact_mod_cast roughScale
  refine FirstHitEnvelopes.physical_fee_from_signed_bound (by decide) (by have := row.positive; omega)
    prime last before space rough ?_ bound
  intro q hq
  obtain ⟨pr, earlier, price, _⟩ := Restart.marks (i:=i) scale mass q hq
  exact ⟨pr, earlier, rebate.symm ▸ price⟩

def PaidAddresses (reference trim lo hi : ℕ) (frames : ℕ → Frame) (last : ℕ)
    (fee : ℕ → ℕ) : Prop :=
  ∀ k, 1792 ≤ k → k < hi-trim →
    ∃ j ≤ last, Restart.level 128 j ≤ k ∧ 2*Restart.level 128 j+(hi-trim) ≤ 2*hi ∧
      rawOffer reference trim lo hi (frames j) j k ≤ (((hi-trim)*fee k:ℕ):ℤ)

theorem paid_quote {reference trim lo hi last n A p : ℕ} {frames : ℕ → Frame} {fee : ℕ → ℕ}
    (row : FeeRow reference trim lo hi) (scale : 2*trim ≤ Layout.level 128)
    (roughScale : 2*trim ≤ 1792) (mass : MassEdgeBound)
    (sound : ∀ j ≤ last, StageSound reference trim n A (lo-1) j (frames j))
    (paid : PaidAddresses reference trim lo hi frames last fee)
    (prime : p.Prime) (cut : 2^14 ≤ p) (lastPrime : (p:ℝ) < edge (hi-trim:ℕ)) :
    (p:ℝ)*((Grid.Q:ℝ)/width n)*localFee n A p (2^14:ℕ) (2*hi:ℕ) (hi-trim:ℕ)/(hi-trim:ℕ) ≤
      fee (smallScore p) := by
  have lower : 1792 ≤ smallScore p := (Nat.le_log2 (pow_ne_zero 128 prime.ne_zero)).mpr (by
    have power := Nat.pow_le_pow_left cut 128
    rwa [←pow_mul] at power)
  have upper := (BuchstabTwoCut.score_lt_edge prime).mpr lastPrime
  obtain ⟨j, live, before, room, word⟩ := paid (smallScore p) lower upper
  exact paid_address row scale roughScale mass (sound j live) prime cut lastPrime before room word

#print axioms offer_sound
#print axioms paid_address
#print axioms paid_quote

end
end OppermannP2.HalfTerminalQuadratic.Rebased
