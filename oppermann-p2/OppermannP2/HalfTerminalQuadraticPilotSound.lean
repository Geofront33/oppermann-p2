import OppermannP2.HalfTerminalQuadraticPilot
import Mathlib.Tactic.NormNum.Prime

/-! Prime-group and signed mass certificates for the local terminal probes. -/

namespace OppermannP2.HalfTerminalQuadratic.Pilot

open Finset LegendreP2 LegendreP2.FiniteSieve

set_option maxRecDepth 6000
set_option maxHeartbeats 600000
set_option exponentiation.threshold 1700

private theorem coeff_singleton_one (p : ℕ) : BlockSieve.coeff ({p} : Finset ℕ) 1 = (p:ℝ)⁻¹ := by
  simp [BlockSieve.coeff,Finset.powersetCard_one,BlockSieve.divisor]

theorem firstHard_cert : Greaves.GroupCertificate Grid.Q terminalHigh {13} firstHard 1 := by
  refine ⟨by decide,by simp [firstHard],?_ ,?_ ,?_⟩
  · intro p hp
    rw [Finset.mem_singleton.mp hp]
    norm_num
  · intro p hp
    rw [Finset.mem_singleton.mp hp]
    norm_num [firstHard]
  · intro i _
    rcases i with _|i
    · change (8796093022208:ℝ) ≤ 8796093022208*(1^0*BlockSieve.coeff {13} 0) ∧ _
      norm_num [Grid.Q,firstHard,BlockSieve.coeff,BlockSieve.divisor]
    rcases i with _|i
    · rw [coeff_singleton_one]
      change (676622540169:ℝ) ≤ 8796093022208*(1^1*(13:ℝ)⁻¹) ∧
        8796093022208*(1^1*(13:ℝ)⁻¹) ≤ 676622540170
      norm_num
    · have empty : (({13} : Finset ℕ).powersetCard (i+2)) = ∅ :=
        Finset.powersetCard_eq_empty.mpr (by simp)
      have get : (#[8796093022208,676622540169] : Array ℕ)[i+2]? = none :=
        Array.getElem?_eq_none (by simp)
      norm_num [BlockSieve.coeff,empty,firstHard,get]

def firstMarkedPrimes : Finset ℕ := {5801,5807,5813,5821}

private theorem markedLayer1 :
    firstMarkedPrimes.powersetCard 1 = {{5801},{5807},{5813},{5821}} := by decide +kernel

private theorem markedLayer2 :
    firstMarkedPrimes.powersetCard 2 =
      {{5801,5807},{5801,5813},{5801,5821},{5807,5813},{5807,5821},{5813,5821}} := by decide +kernel

private theorem markedLayer3 :
    firstMarkedPrimes.powersetCard 3 =
      {{5801,5807,5813},{5801,5807,5821},{5801,5813,5821},{5807,5813,5821}} := by decide +kernel

private theorem markedLayer4 :
    firstMarkedPrimes.powersetCard 4 =
      {{5801,5807,5813,5821}} := by decide +kernel

private theorem markedCard : firstMarkedPrimes.card = 4 := by decide +kernel

theorem firstMarked_cert : Greaves.GroupCertificate Grid.Q terminalHigh firstMarkedPrimes firstMarked 1 := by
  refine ⟨by decide,fun _ => markedCard.le,?_ ,?_ ,?_⟩
  · intro p h
    simp only [firstMarkedPrimes,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl <;> norm_num
  · intro p h
    simp only [firstMarkedPrimes,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl <;> norm_num [firstMarked]
  · intro i _
    have large (h : 4 < i) : firstMarkedPrimes.powersetCard i = ∅ :=
      Finset.powersetCard_eq_empty.mpr (markedCard ▸ h)
    by_cases h : 4 < i
    · rw [show BlockSieve.coeff firstMarkedPrimes i = 0 by simp [BlockSieve.coeff,large h]]
      have get : (#[8796093022208,6055318670,1561539,178,0] : Array ℕ)[i]? = none :=
        Array.getElem?_eq_none (by simp; omega)
      have low : firstMarked.low i = 0 := by
        change (#[8796093022208,6055318670,1561539,178,0] : Array ℕ)[i]?.getD 0 = 0
        rw [get]
        rfl
      simp [low]
    have h : i < 5 := by omega
    interval_cases i <;>
      simp only [BlockSieve.coeff,BlockSieve.divisor,markedLayer1,markedLayer2,markedLayer3,
        markedLayer4,Finset.powersetCard_zero]
    all_goals
      try simp (disch := decide) only [Finset.sum_insert,Finset.prod_insert]
      norm_num [Grid.Q,firstMarked]

/-- No earlier non-wheel prime occurs, and the first exact block is the singleton 13. -/
theorem firstHard_mem {p : ℕ} :
    p ∈ ({13} : Finset ℕ) ↔ p.Prime ∧ 11 < p ∧ p^128 ≤ 2^474 := by
  constructor
  · intro h
    rw [Finset.mem_singleton.mp h]
    norm_num
  · rintro ⟨prime,lower,upper⟩
    have bound : p < 14 := by
      by_contra! h
      exact (not_le_of_gt (by norm_num : 2^474 < (14:ℕ)^128))
        ((Nat.pow_le_pow_left h 128).trans upper)
    have different : p ≠ 12 := by
      rintro rfl
      exact (by norm_num : ¬Nat.Prime 12) prime
    rw [Finset.mem_singleton]
    omega

private theorem marked_candidates (q : Fin 32) :
    Nat.Prime (5793+q.val) → 5793+q.val ∈ firstMarkedPrimes := by
  fin_cases q <;> norm_num [firstMarkedPrimes]

/-- The exactly enumerated first marked one-score bin. -/
theorem firstMarked_mem {p : ℕ} :
    p ∈ firstMarkedPrimes ↔ p.Prime ∧ 2^1600 < p^128 ∧ p^128 ≤ 2^1601 := by
  constructor
  · intro h
    simp only [firstMarkedPrimes,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl <;> norm_num [firstMarked]
  · rintro ⟨prime,lower,upper⟩
    have left : 5793 ≤ p := by
      by_contra! h
      have hp := Nat.pow_le_pow_left (by omega : p ≤ 5792) 128
      exact (not_le_of_gt lower) (hp.trans (by norm_num))
    have right : p < 5825 := by
      by_contra! h
      exact (not_le_of_gt (by norm_num : 2^1601 < (5825:ℕ)^128))
        ((Nat.pow_le_pow_left h 128).trans upper)
    have eq : 5793 + (p-5793) = p := by omega
    have result := marked_candidates ⟨p-5793,by omega⟩
    simpa only [eq] using result (eq.symm ▸ prime)

theorem firstHard_bound {n A lower upper d : ℕ} (large : 2^60 ≤ n)
    (fit : lower ≤ 33536) (row : InFiniteScore lower upper n)
    (cell : TerminalCell lower (Greaves.Wheel.Full.primes ∪ {13}) d 31000) :
    HalfJoint.hardMass Grid.Q n A d (Greaves.Wheel.Full.primes ∪ {13}) ≤ 1687163005841 ∧
      -HalfJoint.hardMass Grid.Q n A d (Greaves.Wheel.Full.primes ∪ {13}) ≤ -1687162389702 := by
  have wheelPrimes : ∀ p ∈ Greaves.Wheel.Full.primes, Nat.Prime p := by
    intro p hp
    simp only [Greaves.Wheel.Full.primes,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  have count (x : ℕ) : (LegendreP2.Joint.hits {13} x).card ≤ 1 :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans (by decide)
  have h := terminalHardAfter_sound (M:=1) (A:=A) (by decide) (by decide) firstHard_cert
    (by decide) wheelPrimes cell (fun x _ _ => count x) terminalWheel
    (fun c => terminalWheel_sound large fit row c)
  obtain ⟨pos,neg⟩ := terminalHardAfter_at Grid.Q 1 firstHard terminalWheel (s:=31000) (by decide)
  have upperEq := pos.trans (congrArg Prod.fst firstHard_checked)
  have lowerEq := neg.trans (congrArg Prod.snd firstHard_checked)
  refine ⟨h.1.trans_eq (congrArg (fun z : ℤ => (z:ℝ)) upperEq), h.2.trans_eq ?_⟩
  simpa only [Int.cast_neg,Int.cast_ofNat] using congrArg (fun z : ℤ => (z:ℝ)) lowerEq

private theorem advance_hard_local (old : TerminalWords) (base : Table) (initial : Bool)
    (Q level previousWeight M : ℕ) (g : Group) {s : ℕ} (fits : s ≤ terminalHigh) :
    let staged := old.advance base initial Q level previousWeight M g
    (staged.hard.pos s,staged.hard.neg s) = hardAt Q M g old.hard s := by
  obtain ⟨pos,neg⟩ := terminalHardAfter_at Q M g old.hard fits
  simp only [TerminalWords.advance,pos,neg,Prod.eta]

/-- Read the actual recurrence at the score-1601 probe address. -/
theorem firstMarked_words_checked :
    let staged := (TerminalWords.seed markedInput).advance markedInput true Grid.Q 0 0 4 firstMarked
    ((staged.hard.pos 30845,staged.hard.neg 30845),
     (List.range 4).map (fun m => (staged.marks m 30845 true,staged.marks m 30845 false))) =
    firstMarkedOutput := by
  let old := TerminalWords.seed markedInput
  let staged := old.advance markedInput true Grid.Q 0 0 4 firstMarked
  have live : 30845 ≤ terminalHigh := by decide
  have hard := advance_hard_local old markedInput true Grid.Q 0 0 4 firstMarked live
  have marks : (List.range 4).map (fun m => (staged.marks m 30845 true,staged.marks m 30845 false)) =
      (List.range 4).map (fun m =>
        (markAt old markedInput true true Grid.Q 0 0 4 firstMarked 30845 m,
         markAt old markedInput true false Grid.Q 0 0 4 firstMarked 30845 m)) := by
    apply List.map_congr_left
    intro m _
    exact Prod.ext
      (TerminalWords.advance_mark_local old markedInput true true Grid.Q 0 0 4 firstMarked live m)
      (TerminalWords.advance_mark_local old markedInput true false Grid.Q 0 0 4 firstMarked live m)
  exact (congrArg₂ Prod.mk hard marks).trans firstMarked_checked

#print axioms firstHard_bound
#print axioms firstMarked_mem
#print axioms firstMarked_cert
#print axioms firstMarked_words_checked

end OppermannP2.HalfTerminalQuadratic.Pilot
