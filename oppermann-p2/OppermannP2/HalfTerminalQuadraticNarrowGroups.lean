import OppermannP2.HalfTerminalQuadraticNarrowReplay
import OppermannP2.HalfTerminalQuadraticCompressedLayout
import OppermannP2.Analytic.ReciprocalVerifiedCore

/-! The prime sets, hit bounds and upward labels at the narrow-row splice. -/

namespace OppermannP2.HalfTerminalQuadratic.NarrowReplay

open Finset LegendreP2 LegendreP2.FiniteSieve Cutpoints
open LegendreP2.Greaves (GroupCertificate)
open LegendreP2.Joint (hits)
open LegendreP2.MarkBuckets (bucket)
open SieveMass (halfInterval)
open HalfJoint.ImplicitGroups (MassEdgeBound)
open private score_members from OppermannP2.HalfTerminalQuadraticRowCost

set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

def bankHitCap (a : ℕ) (g : Group) : ℕ := min g.size (61626/a)

theorem State.bank_hit_advance_sound {n A a b : ℕ} {g : Group} {old : State}
    (band : InFiniteScore 30812 30813 n) (side : A=n^2 ∨ A=n*(n+1)) (valid : old.Sound n A)
    (earlier : old.primes=bucket 1600 a) (early : 1600 ≤ a) (window : a ≤ 3200)
    (ordered : old.level ≤ g.score) (label : g.score=b) (range : a ≤ b)
    (cert : GroupCertificate Grid.Q terminalHigh (bucket a b) g 1)
    (size : (bucket a b).card=g.size) (nonempty : 0<g.size) :
    (old.advance (bucket a b) g (bankHitCap a g)).Sound n A := by
  have apart : Disjoint (base∪old.primes) (bucket a b) := by
    rw [earlier,show base=(5793:ℕ).primesBelow from rfl,←HardReplay.cutoff_eq,Greaves.First.prior_union early]
    exact Greaves.First.bucket_disjoint.symm
  have runs : 0 < bankHitCap a g := lt_min nonempty (Nat.div_pos (by omega) (by omega))
  apply State.advance_sound band valid cert ordered (by rw [label]; omega) runs apart (fun _=>size)
  intro x hx
  apply le_min
  · exact (card_le_card (filter_subset _ _)).trans_eq size
  · apply hit_limit band (show 30813≤30813 from le_rfl) side hx (by omega) cert.primes
    intro p hp
    obtain ⟨pr,low,_⟩ := score_members.mp hp
    exact (Nat.le_log2 (pow_ne_zero 128 pr.ne_zero)).mp low

noncomputable def implicitCut (u : ℕ) : ℕ := cut (2^25) (target u)

noncomputable def implicitPrimes (u : ℕ) : Finset ℕ := (implicitCut u+1).primesBelow

theorem implicit_bank_start : implicitPrimes 3200 = Greaves.First.prior 3200 :=
  Compressed.prior_first

theorem bank_to_implicit {old : State} (prior : old.primes = bucket 1600 3200) :
    base ∪ old.primes = implicitPrimes 3200 := by
  rw [prior,implicit_bank_start,show base=(5793:ℕ).primesBelow from rfl,
    ←HardReplay.cutoff_eq,Greaves.First.prior_union (by decide : 1600 ≤ 3200)]

private theorem implicit_cut_mono {a b : ℕ} (positive : 0 < a) (order : a ≤ b) :
    implicitCut a ≤ implicitCut b := by
  unfold implicitCut target
  apply cut_mono _
  apply Real.log_le_log (by positivity)
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact_mod_cast order

theorem implicit_prior_union {a b : ℕ} (positive : 0<a) (order : a ≤ b) :
    implicitPrimes a ∪ Cutpoints.block a b = implicitPrimes b := by
  ext p
  simp only [implicitPrimes,mem_union,Nat.mem_primesBelow,Cutpoints.block,mem_filter,mem_Ioc]
  change (p < implicitCut a+1 ∧ p.Prime) ∨ (implicitCut a < p ∧ p ≤ implicitCut b) ∧ p.Prime ↔
    p < implicitCut b+1 ∧ p.Prime
  have larger := implicit_cut_mono positive order
  constructor
  · rintro (⟨small,prime⟩|⟨⟨_,upper⟩,prime⟩) <;> exact ⟨by omega,prime⟩
  · rintro ⟨upper,prime⟩
    by_cases before : p ≤ implicitCut a
    · exact Or.inl ⟨by omega,prime⟩
    · exact Or.inr ⟨⟨by omega,by omega⟩,prime⟩

def implicitGroup (a b : ℕ) : Group := roundGroup 2 (Implicit.group Grid.Q terminalHigh a b)

def implicitHitCap (a : ℕ) : ℕ := 61626/Implicit.lowerLabel a

theorem State.implicit_advance_sound {n A a b : ℕ} {old : State}
    (mass : MassEdgeBound) (band : InFiniteScore 30812 30813 n) (side : A=n^2 ∨ A=n*(n+1))
    (valid : old.Sound n A) (previous : base∪old.primes=implicitPrimes a)
    (ha : a=3200 ∨ 3202≤a) (hb : a+2≤b) (span : b≤8192)
    (order : old.level ≤ (implicitGroup a b).score) :
    (old.advance (Cutpoints.block a b) (implicitGroup a b) (implicitHitCap a)).Sound n A := by
  let raw := Implicit.group Grid.Q terminalHigh a b
  have cert : GroupCertificate Grid.Q terminalHigh (Cutpoints.block a b) raw 1 :=
    Implicit.certified mass (by decide) ha hb
  have rounded : GroupCertificate Grid.Q terminalHigh (Cutpoints.block a b) (implicitGroup a b) 1 :=
    roundGroup_cert (by decide) cert
  have scoreRange : raw.score ≤ (implicitGroup a b).score := roundGroup_score (by decide) raw
  have enough : 944 ≤ raw.score := by change 944≤b+LegendreP2.ImplicitBlock.pad b; omega
  have apart : Disjoint (base∪old.primes) (Cutpoints.block a b) := by
    rw [previous]
    apply disjoint_left.mpr
    intro p previous prime
    have left : p < implicitCut a+1 := (Nat.mem_primesBelow.mp previous).1
    have right : implicitCut a < p := (mem_Ioc.mp (mem_filter.mp prime).1).1
    omega
  have firstCut := Implicit.lowerLabel_eq (show 3200≤a by omega) (show a≤10400 by omega)
  have low : 0<Implicit.lowerLabel a := by rw [firstCut]; split_ifs <;> omega
  have high : Implicit.lowerLabel a ≤ 61626 := by rw [firstCut]; split_ifs <;> omega
  have nonempty : 0 < implicitHitCap a := Nat.div_pos high low
  apply State.advance_sound band valid rounded order (enough.trans scoreRange) nonempty apart
  · intro falseSize
    have large : terminalHigh < raw.size*raw.score := by
      rw [Nat.mul_comm]
      exact Nat.lt_mul_div_succ terminalHigh cert.score_pos
    exact False.elim (large.not_ge ((Nat.mul_le_mul_left raw.size scoreRange).trans falseSize))
  · intro x hx
    exact hit_limit band (show 30813≤30813 from le_rfl) side hx low cert.primes
      (fun _ hp=>Implicit.prime_from_lowerLabel mass ha hp)

theorem State.implicit_advance_primes {a b M : ℕ} {g : Group} {old : State}
    (previous : base∪old.primes=implicitPrimes a) (positive : 0<a) (order : a ≤ b) :
    base∪(old.advance (Cutpoints.block a b) g M).primes=implicitPrimes b := by
  change base∪(old.primes∪Cutpoints.block a b)=implicitPrimes b
  rw [←Finset.union_assoc,previous,implicit_prior_union positive order]

theorem State.verified_implicit_advance_sound {n A a b : ℕ} {old : State}
    (band : InFiniteScore 30812 30813 n) (side : A=n^2 ∨ A=n*(n+1))
    (valid : old.Sound n A) (previous : base∪old.primes=implicitPrimes a)
    (ha : a=3200 ∨ 3202≤a) (hb : a+2≤b) (span : b≤8192)
    (order : old.level ≤ (implicitGroup a b).score) :
    (old.advance (Cutpoints.block a b) (implicitGroup a b) (implicitHitCap a)).Sound n A :=
  State.implicit_advance_sound verified_joint_mass_edge band side valid previous ha hb span order

#print axioms State.bank_hit_advance_sound
#print axioms State.verified_implicit_advance_sound

end OppermannP2.HalfTerminalQuadratic.NarrowReplay
