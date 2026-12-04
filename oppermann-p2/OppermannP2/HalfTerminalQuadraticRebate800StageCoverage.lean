import OppermannP2.HalfTerminalQuadraticRebate800StageReads
import OppermannP2.HalfTerminalQuadraticOrdinaryPackedScan

/-! A scan block retains its last state and gives existential read witnesses
for all of its internal stages. Adjacent blocks combine at one stage boundary. -/

namespace OppermannP2.HalfTerminalQuadratic.Rebate800StageReads

open Rebate800Budget (rowLo rowHi row_bounds)
open Rebate800Schedule (State count)
open OrdinaryPackedRuns (Plan PackedState scanReads scanReads_sound)
open Rebate800RightEndpoints (BandColumn checkCoverAt)
open Rebate800Schedule (headSlot)
open Rebate800FeeData (GuardedReadsAt)

set_option Elab.async false
set_option maxRecDepth 50000
set_option exponentiation.threshold 45000

def CoveredStages (guard first last : ℕ) : Prop :=
  ∀ n (i : Fin 544), InFiniteScore (rowLo i) (rowHi i) n → ∀ A, A=n^2 ∨ A=n*(n+1) →
    ∀ k, first≤k → k<last → ∃ words, State n A (rowLo i) k words ∧ Evidence guard k words

theorem CoveredStages.append {guard a b c : ℕ}
    (first : CoveredStages guard a b) (last : CoveredStages guard b c) :
    CoveredStages guard a c := by
  intro n i inside A side k low high
  by_cases within : k < b
  · exact first n i inside A side k low within
  · exact last n i inside A side k (Nat.le_of_not_gt within) high

theorem CoveredStages.restrict {guard a b first last : ℕ} (covered : CoveredStages guard a b)
    (lower : a≤first) (upper : last≤b) : CoveredStages guard first last := by
  intro n i inside A side k lo hi
  exact covered n i inside A side k (lower.trans lo) (hi.trans_le upper)

theorem row_inputs {n : ℕ} {i : Fin 544} (band : InFiniteScore (rowLo i) (rowHi i) n) :
    2^60≤n ∧ rowLo i≤33536 ∧ rowHi i≤31296 := by
  obtain ⟨lower,_,upper,_⟩ := row_bounds i
  refine ⟨?_,by omega,upper⟩
  by_contra! small
  have left := (Nat.pow_le_pow_right (by decide : 0<2) lower).trans band.1
  have right := Nat.pow_le_pow_left (Nat.succ_le_of_lt small) 128
  rw [←pow_mul] at right
  have gap : (2:ℕ)^(60*128)<2^29504 := Nat.pow_lt_pow_right (by decide) (by decide)
  exact (not_lt_of_ge (left.trans right)) gap

theorem guardedReads_of_covered_stages {guard n : ℕ} (all : CoveredStages guard 0 (count+1)) :
    GuardedReadsAt guard n :=
  guardedReads_of_stages fun i inside A side slot fits =>
    all n i inside A side slot (Nat.zero_le _) (Nat.lt_succ_of_le fits)

def AnchorSound (slot : ℕ) (words : PackedState) : Prop :=
  ∀ {n A lo hi : ℕ}, 2^60≤n → lo≤33536 → InFiniteScore lo hi n → hi≤31296 →
    A=n^2 ∨ A=n*(n+1) → State n A lo slot words.read

def CertifiedBlock (guard start stop : ℕ) (input output : PackedState) : Prop :=
  AnchorSound start input → CoveredStages guard (start+1) (stop+1) ∧ AnchorSound stop output

theorem CertifiedBlock.append {guard start middle stop : ℕ} {a b c : PackedState}
    (first : CertifiedBlock guard start middle a b) (last : CertifiedBlock guard middle stop b c) :
    CertifiedBlock guard start stop a c := by
  intro initial
  obtain ⟨earlier,edge⟩ := first initial
  obtain ⟨later,finish⟩ := last edge
  exact ⟨earlier.append later,finish⟩

theorem certified_block {guard start : ℕ} {plans : List Plan}
    {input output : PackedState} {columns : ℕ → BandColumn} {ranges : ℕ → List Range}
    (known : AnchorSound start input)
    (checked :
      scanReads (fun slot p => check guard columns ranges slot p.read) start input plans=some output)
    (head : ∀ k, 1600≤k → k<8193 → start < headSlot k → headSlot k ≤ start+plans.length →
      checkCoverAt guard k 0 (columns k).bands = true)
    (tail : checkRouting ranges = true) :
    CoveredStages guard (start+1) (start+plans.length+1) ∧ AnchorSound (start+plans.length) output := by
  have block {n : ℕ} {i : Fin 544} (band : InFiniteScore (rowLo i) (rowHi i) n) {A : ℕ}
      (side : A=n^2 ∨ A=n*(n+1)) :
      State n A (rowLo i) (start+plans.length) output.read ∧
        ∀ k, start < k → k ≤ start+plans.length → ∃ words, State n A (rowLo i) k words ∧ Evidence guard k words := by
    obtain ⟨large,fit,upper⟩ := row_inputs band
    obtain ⟨endState,observed⟩ :=
      scanReads_sound checked large fit band upper side (known large fit band upper side)
    refine ⟨endState,?_⟩
    intro slot low high
    obtain ⟨state, physical, read⟩ := observed slot low high
    exact ⟨state.read,physical,Evidence.of_check
      (fun k a b atSlot => head k a b (atSlot.symm ▸ low) (atSlot.symm ▸ high)) tail read⟩
  constructor
  · intro n i band A side k low high
    exact (block band side).2 k (by omega) (by omega)
  · intro n A lo hi large fit band upper side
    exact (scanReads_sound checked large fit band upper side (known large fit band upper side)).1

theorem certified_block_independent {guard start : ℕ} {plans : List Plan}
    {input output : PackedState} {columns : ℕ → BandColumn} {ranges : ℕ → List Range}
    (checked :
      scanReads (fun slot p => check guard columns ranges slot p.read) start input plans=some output)
    (head : ∀ k, 1600≤k → k<8193 → start < headSlot k → headSlot k ≤ start+plans.length →
      checkCoverAt guard k 0 (columns k).bands = true)
    (tail : checkRouting ranges = true) :
    CertifiedBlock guard start (start+plans.length) input output :=
  fun known => certified_block known checked head tail

#print axioms CertifiedBlock.append
#print axioms certified_block_independent
#print axioms certified_block
#print axioms guardedReads_of_covered_stages

end OppermannP2.HalfTerminalQuadratic.Rebate800StageReads
