import OppermannP2.HalfTerminalFiveAdvance
import LegendreP2.JointTerminalCachedExpr

/-! Compile the five-column recurrence to signed, packed word operations. -/

namespace OppermannP2.HalfTerminalFive.Program

open Finset LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Terminal.Machine (unitValue)
open LegendreP2.Joint.Packed (Expr scalarTerm bias)
open LegendreP2.Joint (linear)
open LegendreP2.Joint.Direct25 (term)
open HalfTerminalQuadratic (terminalHigh)

abbrev count : ℕ := 34176

def cap (g : Group) (c j : ℕ) : ℕ :=
  let zeroCut := 33122+832*c-(j+1)*(g.score-832)
  let extraCut := if j=0 ∨ j+1 ≤ g.size ∧ j+1 ≤ 3 then
    terminalHigh+1-(j+1)*g.score else 0
  min (terminalHigh+1-j*g.score) (max zeroCut extraCut)

theorem cap_iff {g : Group} {s c j : ℕ} (rebate : 832 ≤ g.score) :
    s<cap g c j ↔ j*g.score+s ≤ terminalHigh ∧
      (0 < correctionAmount g s c j →
        (j=0 ∨ j+1 ≤ g.size ∧ j+1 ≤ 3) ∧ (j+1)*g.score+s ≤ terminalHigh) := by
  have factor : (((j+1)*(g.score-832):ℕ):ℤ)=((j+1:ℕ):ℤ)*((g.score:ℤ)-832) := by
    rw [Nat.cast_mul,Nat.cast_sub rebate]
    norm_num
  unfold cap correctionAmount referenceResidual
  dsimp only
  rw [lt_min_iff,lt_max_iff]
  split_ifs with extra
  · constructor <;> intro bounds
    · refine ⟨by omega,?_⟩
      intro pos
      exact ⟨extra,by omega⟩
    · refine ⟨by omega,?_⟩
      by_cases pos : 0<((j+1:ℕ):ℤ)*((g.score:ℤ)-832)-(33121-(s:ℤ)+832*(c:ℤ))
      · have fits := (bounds.2 pos).2
        exact Or.inr (by omega)
      · exact Or.inl (by omega)
  · constructor <;> intro bounds
    · exact ⟨by omega,by omega⟩
    · refine ⟨by omega,Or.inl ?_⟩
      by_contra! bad
      exact extra ((bounds.2 (by omega)).1)

def signedShift (up : Bool) (a : ℤ) : ℤ := if up then a else -a

def centerSlot (up : Bool) : ℕ := if up then 6 else 7

def rightSlot (up : Bool) : ℕ := if up then 8 else 9

def res (c : ℕ) : Expr := .sub (.num (33121+832*(c:ℤ))) .coord

def rightPrice (initial : Bool) (previous : ℤ) : Expr :=
  let a := res 1
  if initial then .hard a 2 3 0 else
    .least
      (.add (.hard (.num previous) 0 1 0) (.hard (.sub a (.num previous)) 2 3 0))
      (.add (.get 6 0) (.hard (.num 832) 2 3 0))

def fallback (g : Group) (c : ℕ) (up : Bool) : Expr :=
  let b := (g.score:ℤ)-832
  let a := res c
  if up then .add (.hard (.num b) 0 1 0) (.hard (.sub a (.num b)) 4 5 0)
  else .hard (.sub (.num 0) a) 4 5 0

def layer (g : Group) (c : ℕ) (up : Bool) (i : ℕ) : Expr :=
  let stored := if c=0 then centerSlot up else rightSlot up
  if i=0 then .get stored 0 else
    let direction := flip up i
    let k := i*g.score
    let moved := signedShift direction (832*((c+i-1:ℕ):ℤ))
    .term (g.low i) (g.high i) (.add (.get (rightSlot direction) k) (.hard (.num moved) 2 3 k))

def accumulation (g : Group) (c : ℕ) (up : Bool) : ℕ → Expr
  | 0 => layer g c up 0
  | j+1 => .add (accumulation g c up j) (layer g c up (j+1))

def correction (g : Group) (c j : ℕ) : Expr :=
  let amount := .sub (.num (((j+1:ℕ):ℤ)*((g.score:ℤ)-832))) (res c)
  .hard amount (10+j) 14 ((j+1)*g.score)

def offer (g : Group) (c : ℕ) (up : Bool) (previous : Expr) (j : ℕ) : Expr :=
  let accepted := cap g c j
  if up=decide (Even j) ∧ j ≤ g.size ∧ 0<accepted then
    .left accepted (.least previous (.add (accumulation g c up j) (correction g c j))) previous
  else previous

def markPrice (g : Group) (c : ℕ) (up : Bool) : Expr :=
  let stored := if c=0 then centerSlot up else rightSlot up
  .left ((c+1)*g.score) (.get stored 0)
    (([0,1,2,3] : List ℕ).foldl (offer g c up) (fallback g c up))

def shiftRightNeg (g : Group) : Expr :=
  .left (2*g.score) (.get 9 0)
    (.least (.get 9 0) (.add (.get 7 0) (.hard (.num (-832)) 4 5 0)))

#print axioms cap_iff

end OppermannP2.HalfTerminalFive.Program
