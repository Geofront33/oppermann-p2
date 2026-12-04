import OppermannP2.HalfTerminalFiveTransition

/-! Advance the three marked columns together with both hard columns. -/

namespace OppermannP2.HalfTerminalFive

open Finset LegendreP2 LegendreP2.FiniteSieve HalfJoint
open LegendreP2.Greaves (GroupCertificate)
open LegendreP2.Joint (linear)
open HalfTerminalQuadratic (TerminalCell terminalHigh marked_fallback_words
  signed_at_translated_word terminal_hard_step_sound)

set_option maxRecDepth 6000
attribute [local irreducible] LegendreP2.FiniteSieve.step

def admissible (g : Group) (s c j : ℕ) (up : Bool) : Prop :=
  up = decide (Even j) ∧ j ≤ g.size ∧ s+j*g.score ≤ terminalHigh ∧
    (0 < correctionAmount g s c j →
      (j=0 ∨ j+1 ≤ g.size ∧ j+1 ≤ 3) ∧ s+(j+1)*g.score ≤ terminalHigh)

instance (g : Group) (s c j : ℕ) (up : Bool) : Decidable (admissible g s c j up) := by
  unfold admissible
  infer_instance

def State.choose (old : State) (base : Table) (initial : Bool) (previous : ℤ)
    (g : Group) (s c : ℕ) (up : Bool) (fallback : ℤ) : ℤ :=
  ([0,1,2,3] : List ℕ).foldl (fun bound j =>
    if admissible g s c j up then min bound (old.truncation base initial previous g s c j up)
    else bound) fallback

def State.advance (old : State) (base : Table) (initial : Bool) (previous : ℤ)
    (g : Group) : State :=
  let hard := step Grid.Q terminalHigh g old.hard
  let b := (g.score:ℤ)-832
  let center up s :=
    if g.score ≤ s then
      let a := referenceResidual s
      let fallback := if up then b*base.pos s+linear (a-b) (hard.pos s) (hard.neg s)
        else linear (-a) (hard.pos s) (hard.neg s)
      old.choose base initial previous g s 0 up fallback
    else old.center up s
  let rightNeg s :=
    if 2*g.score ≤ s then
      let a := referenceResidual s+832
      let fallback := linear (-a) (hard.pos s) (hard.neg s)
      min (old.choose base initial previous g s 1 false fallback)
        (center false s+linear (-832) (hard.pos s) (hard.neg s))
    else old.rightNeg s
  ⟨hard,center,rightNeg⟩

private theorem choose_sound {value : ℝ} {old : State} {base : Table} {initial up : Bool}
    {previous fallback : ℤ} {g : Group} {s c : ℕ} (fallbackBound : value ≤ fallback)
    (offer : ∀ j, admissible g s c j up → value ≤ old.truncation base initial previous g s c j up) :
    value ≤ old.choose base initial previous g s c up fallback := by
  unfold State.choose
  generalize ([0,1,2,3] : List ℕ) = cuts
  induction cuts generalizing fallback with
  | nil => exact fallbackBound
  | cons j cuts ih =>
    simp only [List.foldl_cons]
    apply ih
    split
    next valid =>
      rw [Int.cast_min]
      exact le_min fallbackBound (offer j valid)
    next => exact fallbackBound

theorem State.advance_sound {n A lo level : ℕ} {base marked B : Finset ℕ} {weight : ℕ → ℝ}
    {old : State} {baseTable : Table} {previous : ℤ} {g : Group}
    (valid : old.Sound n A lo base marked weight level) (initial : Bool)
    (empty : initial=true → marked=∅) (previous_nonneg : 0 ≤ previous)
    (prices : ∀ p ∈ marked,0 ≤ weight p ∧ weight p ≤ previous)
    (monotonePrice : previous ≤ (g.score:ℤ)-832)
    (baseBound : ∀ {d s}, TerminalCell lo base d s → hardMass Grid.Q n A d base ≤ baseTable.pos s)
    (prime : ∀ p ∈ base∪marked,p.Prime) (disjoint : Disjoint (base∪marked) B)
    (oldLevel : level ≤ g.score) (rebate : 832 ≤ g.score)
    (newWeight : ∀ p ∈ B,weight p=(g.score:ℝ)-832)
    (cert : GroupCertificate Grid.Q terminalHigh B g 1) :
    (old.advance baseTable initial previous g).Sound n A lo base (marked∪B) weight g.score := by
  let after := old.advance baseTable initial previous g
  let b : ℤ := (g.score:ℤ)-832
  have bPos : 0 ≤ b := previous_nonneg.trans monotonePrice
  have bOrder : (previous:ℝ) ≤ b := by
    exact_mod_cast (show previous ≤ b from monotonePrice)
  have bCast : (b:ℝ)=(g.score:ℝ)-832 := by simp [b]
  have weights : ∀ p ∈ marked∪B,0 ≤ weight p ∧ weight p ≤ b := by
    intro p hp
    rcases mem_union.mp hp with before|added
    · exact ⟨(prices p before).1,(prices p before).2.trans bOrder⟩
    · rw [newWeight p added,←bCast]
      exact ⟨by exact_mod_cast bPos,le_rfl⟩
  have cells {d s} (cell : TerminalCell lo (base∪(marked∪B)) d s) :
      TerminalCell lo ((base∪marked)∪B) d s := by simpa only [union_assoc] using cell
  have hard {d s} (cell : TerminalCell lo (base∪(marked∪B)) d s) :
      hardMass Grid.Q n A d (base∪(marked∪B)) ≤ after.hard.pos s ∧
      -hardMass Grid.Q n A d (base∪(marked∪B)) ≤ after.hard.neg s := by
    simpa only [State.advance,after,union_assoc] using
      terminal_hard_step_sound (by decide) cert disjoint prime (cells cell) old.hard
        (fun kid => valid.hard kid)
  have offers {d s c} (cell : TerminalCell lo (base∪(marked∪B)) d s)
      (column : c ≤ 1) (live : (c+1)*g.score ≤ s) (up : Bool) :
      ∀ j, admissible g s c j up →
        signed Grid.Q n A d (jointWeight n A base (marked∪B) weight
          ((referenceResidual s:ℝ)+832*c)) up ≤ old.truncation baseTable initial previous g s c j up := by
    intro j legal
    obtain ⟨parity,_,room,extra⟩ := legal
    exact State.truncation_sound valid initial empty previous_nonneg prices baseBound
      (cells cell) prime disjoint oldLevel rebate newWeight cert column live room up
      (Or.inl parity) (fun correct => (extra correct).2)
  have baseAt {d s} (cell : TerminalCell lo (base∪(marked∪B)) d s) :
      hardMass Grid.Q n A d base ≤ baseTable.pos s := baseBound cell.previous
  have central {d s} (cell : TerminalCell lo (base∪(marked∪B)) d s)
      (live : g.score ≤ s) (up : Bool) :
      signed Grid.Q n A d (jointWeight n A base (marked∪B) weight (referenceResidual s)) up ≤ after.center up s := by
    obtain ⟨pos,neg⟩ := hard cell
    have fallback := marked_fallback_words (a:=referenceResidual s) weight bPos weights
      (baseAt cell) pos neg
    have cand := offers cell (c:=0) (by decide) (by simpa using live) up
    simp only [Nat.cast_zero,mul_zero,add_zero] at cand
    simp only [after,State.advance,ite_eq_left live] at fallback ⊢
    cases up
    · exact choose_sound fallback.2 cand
    · exact choose_sound fallback.1 cand
  refine ⟨hard,central,?_⟩
  intro d s cell live
  obtain ⟨pos,neg⟩ := hard cell
  have liveCenter : g.score ≤ s := by omega
  have fallback := (marked_fallback_words (a:=referenceResidual s+832) weight bPos weights
    (baseAt cell) pos neg).2
  simp only [Int.cast_add,Int.cast_ofNat] at fallback
  have cand := offers cell (c:=1) (by decide) (by simpa using live) false
  simp only [Nat.cast_one,mul_one] at cand
  have translated := signed_at_translated_word (target:=referenceResidual s+832)
    weight false (central cell liveCenter false) pos neg
  have shift : referenceResidual s+832-referenceResidual s=(832:ℤ) := by omega
  simp only [shift,Int.cast_add,Int.cast_ofNat,ite_eq_right Bool.false_ne_true] at translated
  simp only [after,State.advance,ite_eq_left live, ite_eq_left liveCenter] at fallback translated ⊢
  rw [Int.cast_min]
  exact le_min (choose_sound fallback cand) (by simpa only [Int.cast_add] using translated)

#print axioms State.advance_sound

end OppermannP2.HalfTerminalFive
