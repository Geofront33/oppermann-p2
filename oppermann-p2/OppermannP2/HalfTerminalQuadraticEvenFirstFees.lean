import OppermannP2.HalfTerminalQuadraticEvenPilot
import OppermannP2.HalfTerminalQuadraticEvenSeedRead

/-! Actual prices from the first nonempty even-address marked stage. -/

namespace OppermannP2.HalfTerminalQuadratic.EvenPilot

open Finset LegendreP2 LegendreP2.FiniteSieve LegendreP2.Cutpoints
open LegendreP2.MarkBuckets (bucket)
open LegendreP2.Joint (hits)
open HalfJoint (localFee width)
open Greaves (score)
open private score_members physical_bucket from OppermannP2.HalfTerminalQuadraticRowCost
open private lt_edge from LegendreP2.JointWindow

set_option maxRecDepth 40000
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 35000

noncomputable def firstPrice (k : ℕ) : ℕ :=
  roundedOffer firstExpected 30812 30813 k (EvenSeed.evenOffset 30812 k)

private theorem narrow_large {n : ℕ} (row : InFiniteScore 30812 30813 n) : 2^60≤n := by
  by_contra! small
  have h := Nat.pow_le_pow_left (Nat.succ_le_of_lt small) 128
  rw [←pow_mul] at h
  exact (not_le_of_gt (Nat.pow_lt_pow_right (by decide : (1:ℕ)<2) (by decide : 60*128<30812)))
    (row.1.trans h)

theorem narrowPrice_sound {n A p level : ℕ} {P : Finset ℕ} {w : ℕ → ℝ} {words : TerminalWords}
    (prime : p.Prime) (fromBase : 1600 ≤ level) (lower : level ≤ smallScore p) (upper : smallScore p < 30341)
    (space : 2*level+30341≤61626)
    (marks : ∀ q∈P,q.Prime ∧ score q<(level:ℝ) ∧ score q-944≤w q)
    (state : words.Sound Grid.Q n A 30812 level false ((5793:ℕ).primesBelow) P w) :
    (p:ℝ)*((Grid.Q:ℝ)/width n)*localFee n A p 5793 (61626:ℕ) (30341:ℕ)/(30341:ℕ) ≤
      roundedOffer words 30812 30813 (smallScore p) (EvenSeed.evenOffset 30812 (smallScore p)) := by
  have applies : p∈bucket 1600 30341 := score_members.mpr ⟨prime,by omega,upper⟩
  rw [←physical_bucket] at applies
  have roughPrime : 5793 ≤ p := (mem_filter.mp applies).2
  have last : (p:ℝ)<edge (30341:ℕ) := (BuchstabTwoCut.score_lt_edge prime).mp upper
  have pEdge : edge level ≤ (p:ℝ) :=
    le_of_not_gt (mt (BuchstabTwoCut.score_lt_edge prime).mpr (not_lt_of_ge lower))
  have readable : feeAddress 30812 (smallScore p) (EvenSeed.evenOffset 30812 (smallScore p)) ≤ terminalHigh := by
    unfold feeAddress EvenSeed.evenOffset terminalHigh
    omega
  have rough : (944:ℝ) ≤ score 5793 := by
    have h := Greaves.score_mono (x:=(2:ℝ)^8) (by positivity) (by norm_num : (2:ℝ)^8≤5793)
    rw [HalfGreaves.score_pow_two] at h
    norm_num at h
    exact (by norm_num : (944:ℝ) ≤ 1024).trans h
  have members (q : ℕ) (hq : q ∈ P) :
      q.Prime ∧ q<p ∧ score q<level ∧ score q-((61626:ℝ)-2*30341) ≤ w q := by
    obtain ⟨pr,below,cap⟩ := marks q hq
    have qEdge : (q:ℝ)<edge level := (lt_edge pr _).mp below
    exact ⟨pr,by exact_mod_cast qEdge.trans_le pEdge,below,by linarith only [cap]⟩
  apply fee_of_terminal_words (B:=P) (w:=w) (Y:=30341) (J:=61626) (Q:=Grid.Q) (z:=5793)
    (by decide) (by omega) prime roughPrime last lower (by unfold feeAddress; omega) readable space
    (by norm_num; exact rough) (by simpa only [Nat.cast_ofNat] using members) state
  exact readCharge_rounded (by decide : 30812≤30813) (by decide) (by decide) (smallScore p)
    (EvenSeed.evenOffset 30812 (smallScore p))

theorem firstPrice_sound {n A p : ℕ} (row : InFiniteScore 30812 30813 n)
    (prime : p.Prime) (lower : 1602 ≤ smallScore p) (upper : smallScore p < 30341) :
    (p:ℝ)*((Grid.Q:ℝ)/width n)*localFee n A p 5793 (61626:ℕ) (30341:ℕ)/(30341:ℕ) ≤
      firstPrice (smallScore p) := by
  let w : ℕ → ℝ := fun _ => 658
  have state := firstExpected_sound (A:=A) (w:=w) (narrow_large row) (by decide) row (fun _ _=>rfl)
  apply narrowPrice_sound (level:=1602) prime (by decide) lower upper (by decide) _ state
  intro q hq
  obtain ⟨pr,_,hi⟩ := score_members.mp hq
  have qEdge : (q:ℝ)<edge (1602:ℕ) := (BuchstabTwoCut.score_lt_edge pr).mp hi
  have qScore : score q<1602 := (lt_edge pr _).mpr qEdge
  exact ⟨pr,qScore,by dsimp [w]; linarith⟩

theorem firstPrice_checked : firstPrice 1602 ≤ 538361035836 ∧ firstPrice 1603 ≤ 538342303729 := by
  decide +kernel

noncomputable def secondFrom (before : TerminalWords) : TerminalWords :=
  before.advanceLocal HardReplay.cachedPages.table false Grid.Q 1602 658 8 secondGroup

noncomputable def secondExpected : TerminalWords := secondFrom firstExpected

private theorem second_card : (bucket 1602 1604).card=8 := by
  have count : (Greaves.Bank.numbers 1602 1604).1=8 := by decide +kernel
  rwa [Greaves.Bank.numbers_eq (by decide)] at count

theorem secondFrom_sound {n A : ℕ} {w : ℕ → ℝ} {before : TerminalWords} (row : InFiniteScore 30812 30813 n)
    (prior : before.Sound Grid.Q n A 30812 1602 false ((5793:ℕ).primesBelow) (bucket 1600 1602) w)
    (old : ∀ p∈bucket 1600 1602,w p=(658:ℝ)) (fresh : ∀ p∈bucket 1602 1604,w p=(660:ℝ)) :
    (secondFrom before).Sound Grid.Q n A 30812 1604 false ((5793:ℕ).primesBelow)
      (bucket 1600 1602 ∪ bucket 1602 1604) w := by
  let base := (5793:ℕ).primesBelow
  let words := HardReplay.cachedPages.table
  have large := narrow_large row
  have cut : base∪bucket 1600 1602=Greaves.First.prior 1602 := by
    change ((5793:ℕ).primesBelow)∪bucket 1600 1602=Greaves.First.prior 1602
    rw [←HardReplay.cutoff_eq,Greaves.First.prior_union (by decide : 1600≤1602)]
  have separated : Disjoint (base∪bucket 1600 1602) (bucket 1602 1604) := by
    rw [cut]
    exact Greaves.First.bucket_disjoint.symm
  have prime : ∀ p∈base∪bucket 1600 1602,p.Prime := by
    rw [cut]
    exact fun _ h=>(Nat.mem_primesBelow.mp h).2
  have count (x : ℕ) : (hits (bucket 1602 1604) x).card≤8 :=
    (card_le_card (filter_subset _ _)).trans_eq second_card
  have cap (p : ℕ) (hp : p∈bucket 1600 1602) : 0≤w p ∧ w p≤(658:ℕ) := by
    rw [old p hp]
    norm_num
  have available {d s : ℕ} (cell : TerminalCell 30812 base d s) :
      HalfJoint.hardMass Grid.Q n A d base ≤ words.pos s :=
    (HardReplay.cached_hard HardReplay.pages_checked large (by decide) row cell).1
  have result := TerminalWords.advance_sound (M:=8) (g:=secondGroup) prior secondGroup_cert (by decide)
    (by decide) separated prime (by decide) (Or.inr (by decide)) (by decide)
    (fun _=>by simpa only [secondGroup,freezeGroup] using second_card)
    (previousWeight:=658) cap (by decide)
    (fun p hp=>by simpa only [show secondGroup.score-944=660 by decide,Nat.cast_ofNat] using fresh p hp)
    (fun x _=>count x) words (fun c=>available c)
  exact TerminalWords.advanceLocal_sound result

theorem secondExpected_sound {n A : ℕ} {w : ℕ → ℝ} (row : InFiniteScore 30812 30813 n)
    (old : ∀ p∈bucket 1600 1602,w p=(658:ℝ)) (fresh : ∀ p∈bucket 1602 1604,w p=(660:ℝ)) :
    secondExpected.Sound Grid.Q n A 30812 1604 false ((5793:ℕ).primesBelow)
      (bucket 1600 1602 ∪ bucket 1602 1604) w :=
  secondFrom_sound row (firstExpected_sound (narrow_large row) (by decide) row old) old fresh

theorem secondStored_sound {n A : ℕ} {w : ℕ → ℝ} {before stored : TerminalWords}
    (row : InFiniteScore 30812 30813 n)
    (prior : before.Sound Grid.Q n A 30812 1602 false ((5793:ℕ).primesBelow) (bucket 1600 1602) w)
    (old : ∀ p∈bucket 1600 1602,w p=(658:ℝ)) (fresh : ∀ p∈bucket 1602 1604,w p=(660:ℝ))
    (checks : ∀ i : Fin 133,checkStrideWindow (secondFrom before) stored false 1604 2 (128*i.val) 128=true) :
    (latticeFill HardReplay.cachedPages.table stored 2 660).Sound Grid.Q n A 30812 1604 false
      ((5793:ℕ).primesBelow) (bucket 1600 1602 ∪ bucket 1602 1604) w := by
  apply (secondFrom_sound row prior old fresh).transfer_lattice
  · exact fun _ live even=>even_blocks_cover checks live even
  · intro p hp
    rcases mem_union.mp hp with earlier | later
    · rw [old p earlier]
      norm_num
    · rw [fresh p later]
      norm_num
  · exact fun c=>(HardReplay.cached_hard HardReplay.pages_checked (narrow_large row) (by decide) row c).1

noncomputable def secondPrice (k : ℕ) : ℕ :=
  roundedOffer secondExpected 30812 30813 k (EvenSeed.evenOffset 30812 k)

theorem secondPrice_sound {n A p : ℕ} (row : InFiniteScore 30812 30813 n)
    (prime : p.Prime) (lower : 1604 ≤ smallScore p) (upper : smallScore p < 30341) :
    (p:ℝ)*((Grid.Q:ℝ)/width n)*localFee n A p 5793 (61626:ℕ) (30341:ℕ)/(30341:ℕ) ≤
      secondPrice (smallScore p) := by
  let w : ℕ → ℝ := fun q => if smallScore q<1602 then 658 else 660
  have old (q : ℕ) (hq : q∈bucket 1600 1602) : w q=658 :=
    ite_eq_left (score_members.mp hq).2.2
  have fresh (q : ℕ) (hq : q∈bucket 1602 1604) : w q=660 :=
    ite_eq_right (not_lt_of_ge (score_members.mp hq).2.1)
  have state := secondExpected_sound (A:=A) row old fresh
  apply narrowPrice_sound (level:=1604) prime (by decide) lower upper (by decide) _ state
  intro q hq
  rcases mem_union.mp hq with oldMark | freshMark
  · obtain ⟨pr,_,hi⟩ := score_members.mp oldMark
    have qScore : score q<1602 := (lt_edge pr _).mpr ((BuchstabTwoCut.score_lt_edge pr).mp hi)
    exact ⟨pr,by norm_num; linarith only [qScore],by rw [old q oldMark]; linarith only [qScore]⟩
  · obtain ⟨pr,_,hi⟩ := score_members.mp freshMark
    have qScore : score q<1604 := (lt_edge pr _).mpr ((BuchstabTwoCut.score_lt_edge pr).mp hi)
    exact ⟨pr,by simpa only [Nat.cast_ofNat] using qScore,by rw [fresh q freshMark]; linarith only [qScore]⟩

theorem secondPrice_checked : secondPrice 1604 ≤ 537607995566 ∧ secondPrice 1605 ≤ 537589288944 := by
  decide +kernel

#print axioms firstPrice_sound
#print axioms firstPrice_checked
#print axioms secondPrice_sound
#print axioms secondPrice_checked
#print axioms secondStored_sound

end OppermannP2.HalfTerminalQuadratic.EvenPilot
