import OppermannP2.HalfTerminalQuadraticHardVerified
import OppermannP2.HalfTerminalQuadraticFee
import OppermannP2.HalfTerminalQuadraticRowCost
import OppermannP2.HalfTerminalQuadraticLocalReplay

/-! Soundness of the actual one-score marked group schedule before score 2816. -/

namespace OppermannP2.HalfTerminalQuadratic.ExactReplay

open Finset LegendreP2 LegendreP2.FiniteSieve
open Greaves.First (prior prior_union bucket_disjoint)
open LegendreP2.Joint (hits)
open LegendreP2.MarkBuckets (bucket)
open SieveMass (halfInterval)
open private score_members from OppermannP2.HalfTerminalQuadraticRowCost

set_option maxRecDepth 35000
set_option maxHeartbeats 2200000

def physicalHigh : ℕ := 31552

def base : Finset ℕ := (5793:ℕ).primesBelow

noncomputable def seen (a : ℕ) : Finset ℕ := prior a \ base

def weight (p : ℕ) : ℝ := ((smallScore p+1-944:ℕ):ℝ)

structure Checkpoint where
  level : ℕ
  words : TerminalWords

noncomputable def start : Checkpoint := ⟨0,TerminalWords.seed HardReplay.base⟩

def occupancy (a : ℕ) (g : Group) : ℕ := min g.size (2*physicalHigh/a)

noncomputable def advance (a : ℕ) (s : Checkpoint) : Checkpoint :=
  let g := HardReplay.group a
  if g.size=0 then s else
    ⟨g.score,s.words.advanceLocal HardReplay.base (decide (s.level=0)) Grid.Q s.level
      (s.level-944) (occupancy a g) g⟩

abbrev Sound (n A lower a : ℕ) (s : Checkpoint) : Prop :=
  s.level≤a ∧ (∀ p∈seen a,0 ≤ weight p ∧ weight p ≤ (s.level-944:ℕ)) ∧
    s.words.Sound Grid.Q n A lower s.level (decide (s.level=0)) base (seen a) weight

private theorem base_join {a : ℕ} (early : 1600 ≤ a) : base∪seen a=prior a := by
  have contained : base ⊆ prior a := by
    rw [base,←HardReplay.cutoff_eq,←prior_union early]
    exact subset_union_left
  ext p
  simp only [seen,mem_union,mem_sdiff]
  constructor
  · rintro (h|⟨h,_⟩)
    · exact contained h
    · exact h
  · intro h
    by_cases small : p∈base
    · exact Or.inl small
    · exact Or.inr ⟨h,small⟩

private theorem seen_succ {a : ℕ} (early : 1600≤a) : seen (a+1)=seen a∪bucket a (a+1) := by
  have dis : Disjoint (bucket a (a+1)) base := by
    have dis := bucket_disjoint (a:=a) (b:=a+1)
    rw [←base_join early] at dis
    exact Disjoint.mono_right subset_union_left dis
  rw [seen,←prior_union (Nat.le_succ a)]
  ext p
  simp only [seen,mem_union,mem_sdiff]
  constructor
  · rintro ⟨h|h,small⟩
    · exact Or.inl ⟨h,small⟩
    · exact Or.inr h
  · rintro (⟨h,small⟩|h)
    · exact ⟨Or.inl h,small⟩
    · exact ⟨Or.inr h,fun q=>disjoint_left.mp dis h q⟩

theorem start_sound {n A lower upper : ℕ} (large : 2^60 ≤ n) (fit : lower ≤ 33536)
    (row : InFiniteScore lower upper n) : Sound n A lower 1600 start := by
  have empty : seen 1600=∅ := by simp [seen,base,HardReplay.cutoff_eq]
  rw [Sound,empty]
  refine ⟨by decide,by simp,?_⟩
  have h : HardReplay.Sound n A lower ((5793:ℕ).primesBelow) HardReplay.Through1600.output :=
    HardReplay.physical_hard large fit row
  exact TerminalWords.seed_sound weight HardReplay.base (fun cell => by
    simpa only [base,HardReplay.base,Simd.wordTable,Simd.words,Int.cast_neg] using h cell)

theorem advance_sound {n A lower upper a : ℕ} {s : Checkpoint} (row : InFiniteScore lower upper n)
    (side : A=n^2 ∨ A=n*(n+1)) (high : upper≤physicalHigh)
    (large : 2^60≤n) (fit : lower≤33536)
    (early : 1600≤a) (late : a<2816) (priorState : Sound n A lower a s) :
    Sound n A lower (a+1) (advance a s) := by
  let g := HardReplay.group a
  let B := bucket a (a+1)
  have label : g.score=a+1 := rfl
  have card : g.size=B.card := by simp [g,B,HardReplay.group,Greaves.First.cell,Greaves.First.Descriptor.group,
    Greaves.Bank.numbers_eq (by omega : a+1≤2816)]
  rw [Sound,seen_succ early]
  by_cases empty : g.size=0
  · have b : B=∅ := Finset.card_eq_zero.mp (card.symm.trans empty)
    rw [show bucket a (a+1)=∅ from b,Finset.union_empty]
    simpa only [advance,show (HardReplay.group a).size=0 from empty,ite_true] using
      (show s.level≤a+1 ∧ _ from ⟨priorState.1.trans (Nat.le_succ _),priorState.2⟩)
  have cert := Greaves.First.cell_certificate (upper:=terminalHigh) (a:=a) (b:=a+1) (by omega) (by omega)
  have dis : Disjoint (base∪seen a) B := by
    rw [base_join early]
    exact bucket_disjoint.symm
  have primes : ∀ p ∈ base∪seen a,p.Prime := by
    rw [base_join early]
    exact fun _ h => (Nat.mem_primesBelow.mp h).2
  have fresh : ∀ p∈B,weight p=(g.score-944:ℕ) := by
    intro p hp
    obtain ⟨_,lo,hi⟩ := score_members.mp hp
    unfold weight
    rw [label,show smallScore p=a by omega]
  have count : ∀ x∈halfInterval n A,(hits B x).card ≤ occupancy a g := by
    intro x hx
    apply le_min
    · exact (card_le_card (filter_subset _ _)).trans card.ge
    · apply hit_limit row high side hx (by omega) cert.primes
      intro p hp
      obtain ⟨prime,found,_⟩ := score_members.mp hp
      exact (Nat.le_log2 (pow_ne_zero 128 prime.pos.ne')).mp found
  have live : 0<occupancy a g := lt_min (Nat.pos_of_ne_zero empty)
    ((Nat.le_div_iff_mul_le (by omega)).mpr (by unfold physicalHigh; omega))
  have original : HardReplay.Sound n A lower ((5793:ℕ).primesBelow) HardReplay.Through1600.output :=
    HardReplay.physical_hard large fit row
  have hardBase : ∀ {e t}, TerminalCell lower base e t →
      HalfJoint.hardMass Grid.Q n A e base ≤ HardReplay.base.pos t := fun cell => by
    exact (original cell).1
  have more : s.level≤g.score := priorState.1.trans (by rw [label]; omega)
  have capGood : s.level-944≤g.score-944 := Nat.sub_le_sub_right more 944
  have startOr : decide (s.level=0)=true ∨ 0<s.level := by
    by_cases h : s.level=0
    · simp [h]
    · exact Or.inr (Nat.pos_of_ne_zero h)
  have continued := TerminalWords.advance_sound (M:=occupancy a g) (g:=g) priorState.2.2 cert
    (by decide) live dis primes more startOr (by omega) (fun _=>card.symm) priorState.2.1
    capGood fresh count HardReplay.base hardBase
  simp only [advance,ite_eq_right (show ¬(HardReplay.group a).size=0 from empty)]
  change g.score≤a+1 ∧ (∀ p∈seen a∪B,0≤weight p ∧ weight p≤(g.score-944:ℕ)) ∧ _
  refine ⟨label.le,?_,?_⟩
  · intro p hp
    rcases mem_union.mp hp with old|new
    · exact ⟨(priorState.2.1 p old).1,(priorState.2.1 p old).2.trans (by exact_mod_cast capGood)⟩
    · rw [fresh p new]
      exact ⟨Nat.cast_nonneg _,le_rfl⟩
  · have nz : decide ((HardReplay.group a).score=0)=false := by
      change decide (g.score=0)=false
      rw [label]
      simp
    simpa only [nz,g] using TerminalWords.advanceLocal_sound continued

noncomputable def scan : ℕ → Checkpoint
  | 0 => start
  | j+1 => advance (1600+j) (scan j)

theorem scan_sound {n A lower upper count : ℕ} (row : InFiniteScore lower upper n)
    (side : A=n^2 ∨ A=n*(n+1)) (high : upper ≤ physicalHigh)
    (large : 2^60 ≤ n) (fit : lower ≤ 33536) (stops : 1600+count≤2816) :
    Sound n A lower (1600+count) (scan count) := by
  induction count with
  | zero => exact start_sound large fit row
  | succ j ih =>
    rw [scan,Nat.add_succ]
    exact advance_sound row side high large fit (by omega) (by omega) (ih (by omega))

#print axioms scan_sound

end OppermannP2.HalfTerminalQuadratic.ExactReplay
