import OppermannP2.HalfTerminalFiveState

/-! One directed truncation offer in the five-column recurrence. -/

namespace OppermannP2.HalfTerminalFive

open Finset LegendreP2 LegendreP2.FiniteSieve HalfJoint
open LegendreP2.BlockSieve (divisor)
open LegendreP2.Greaves (GroupCertificate)
open LegendreP2.Joint.Direct25 (term)
open HalfTerminalQuadratic (TerminalCell terminalHigh)

def State.column (state : State) (baseTable : Table) (initial : Bool) (previous : ℤ)
    (s c : ℕ) (up : Bool) : ℤ :=
  if c=0 then state.center up s else state.right baseTable initial previous s up

theorem State.column_sound {n A lo level d s c : ℕ} {base marked : Finset ℕ} {weight : ℕ → ℝ}
    {state : State} (valid : state.Sound n A lo base marked weight level)
    (cell : TerminalCell lo (base∪marked) d s) (live : (c+1)*level ≤ s) (column : c≤1)
    {baseTable : Table} {previous : ℤ} (initial : Bool) (empty : initial=true → marked=∅)
    (previous_nonneg : 0 ≤ previous) (prices : ∀ p∈marked,0 ≤ weight p ∧ weight p ≤ previous)
    (baseMass : hardMass Grid.Q n A d base ≤ baseTable.pos s) (up : Bool) :
    signed Grid.Q n A d (jointWeight n A base marked weight ((referenceResidual s:ℝ)+832*c)) up ≤
      state.column baseTable initial previous s c up := by
  interval_cases c
  · simpa [State.column] using valid.center cell (by simpa using live) up
  · simpa [State.column] using State.right_sound valid cell (by simpa using live) initial
      empty previous_nonneg prices baseMass up

def correctionAmount (g : Group) (s c j : ℕ) : ℤ :=
  (((j+1:ℕ):ℤ))*((g.score:ℤ)-832)-(referenceResidual s+832*(c:ℤ))

def State.correction (state : State) (g : Group) (s c j : ℕ) : ℤ :=
  let charge := correctionAmount g s c j
  if 0 < charge then
    max 0 (charge*addterm Grid.Q g (state.hard.pos (s+(j+1)*g.score)) (j+1))
  else 0

def State.truncation (state : State) (baseTable : Table) (initial : Bool) (previous : ℤ)
    (g : Group) (s c j : ℕ) (up : Bool) : ℤ :=
  let right i := state.right baseTable initial previous (s+i*g.score)
  let hardP i := state.hard.pos (s+i*g.score)
  let hardN i := state.hard.neg (s+i*g.score)
  let first := state.column baseTable initial previous s c up
  (∑ i∈range (j+1),term Grid.Q g (layerQuote c up first right hardP hardN) i)+
    state.correction g s c j

theorem State.truncation_sound {n A lo level d s c j : ℕ} {base marked B : Finset ℕ}
    {weight : ℕ → ℝ} {state : State} {baseTable : Table} {previous : ℤ} {g : Group}
    (valid : state.Sound n A lo base marked weight level) (initial : Bool)
    (empty : initial=true → marked=∅) (previous_nonneg : 0 ≤ previous)
    (prices : ∀ p∈marked,0 ≤ weight p ∧ weight p ≤ previous)
    (baseBound : ∀ {e t}, TerminalCell lo base e t → hardMass Grid.Q n A e base ≤ baseTable.pos t)
    (cell : TerminalCell lo ((base∪marked)∪B) d s)
    (prime : ∀ p∈base∪marked,p.Prime) (disjoint : Disjoint (base∪marked) B)
    (oldLevel : level ≤ g.score) (rebate : 832 ≤ g.score)
    (newWeight : ∀ p∈B,weight p=(g.score:ℝ)-832)
    (cert : GroupCertificate Grid.Q terminalHigh B g 1)
    (column : c≤1) (live : (c+1)*g.score ≤ s) (room : s+j*g.score ≤ terminalHigh) (up : Bool)
    (legalCut : legal up j B.card)
    (extraRoom : 0 < correctionAmount g s c j → s+(j+1)*g.score ≤ terminalHigh) :
    signed Grid.Q n A d (jointWeight n A base (marked∪B) weight ((referenceResidual s:ℝ)+832*c)) up ≤
      state.truncation baseTable initial previous g s c j up := by
  let right i := state.right baseTable initial previous (s+i*g.score)
  let hardP i := state.hard.pos (s+i*g.score)
  let hardN i := state.hard.neg (s+i*g.score)
  let oldCell := cell.previous
  have baseMass := baseBound (TerminalCell.previous (P:=base) (B:=marked) oldCell)
  have center := State.column_sound valid oldCell ((Nat.mul_le_mul_left (c+1) oldLevel).trans live) column
    initial empty previous_nonneg prices baseMass up
  have excludes : ∀ p∈B,d.Coprime p := fun p hp => cell.coprime p (mem_union_right _ hp)
  have bound : g.score ≤ s := by
    exact (by simpa only [one_mul] using Nat.mul_le_mul_right g.score (by omega : 1 ≤ c+1) :
      g.score ≤ (c+1)*g.score).trans live
  unfold State.truncation
  refine truncated_offer_sound weight up right hardP hardN rebate (fun p hp => (prices p hp).1)
    newWeight cert (by decide) (disjoint.mono_left subset_union_right) excludes legalCut
    (by omega) ?_ center ?_ ?_
  · unfold State.correction
    dsimp only
    split_ifs
    · exact le_max_left _ _
    · exact le_rfl
  · intro i hi pos U hU
    have fits : s+i*g.score ≤ terminalHigh :=
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _).trans room
    have child := cell.product disjoint prime cert hU fits
    have data := valid.hard child
    have one_le : 1 ≤ i := Nat.succ_le_of_lt pos
    have each : g.score ≤ i*g.score := by
      simpa only [one_mul] using Nat.mul_le_mul_right g.score one_le
    have quoted := State.right_sound valid child (by omega) initial empty previous_nonneg prices
      (baseBound (TerminalCell.previous (P:=base) (B:=marked) child)) (flip up i)
    have eq : (referenceResidual (s+i*g.score):ℝ)+832 =
        (referenceResidual s:ℝ)-i*g.score+832 := by unfold referenceResidual; push_cast; ring
    rw [eq] at quoted
    exact ⟨quoted,data.1,data.2⟩
  · intro _ correction
    have fits := extraRoom correction
    refine ⟨hardP (j+1),by omega,?_,?_⟩
    · intro U hU
      exact (valid.hard (cell.product disjoint prime cert hU fits)).1
    · unfold State.correction
      dsimp only
      rw [ite_eq_left (show 0 < correctionAmount g s c j from correction)]
      exact le_max_right _ _

#print axioms State.column_sound
#print axioms State.truncation_sound

end OppermannP2.HalfTerminalFive
