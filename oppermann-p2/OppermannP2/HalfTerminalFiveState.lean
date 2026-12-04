import OppermannP2.HalfTerminalFiveRight
import OppermannP2.HalfTerminalFiveCoordinates
import OppermannP2.HalfTerminalQuadraticUpdate

/-! The physical invariant for the five stored columns. -/

namespace OppermannP2.HalfTerminalFive

open Finset LegendreP2 LegendreP2.FiniteSieve HalfJoint
open LegendreP2.Joint (linear linear_ge)
open HalfTerminalQuadratic (TerminalCell)

structure State where
  hard : Table
  center : Bool → ℕ → ℤ
  rightNeg : ℕ → ℤ

structure State.Sound (n A lo : ℕ) (base marked : Finset ℕ) (weight : ℕ → ℝ)
    (level : ℕ) (state : State) : Prop where
  hard : ∀ {d s : ℕ}, TerminalCell lo (base∪marked) d s →
    hardMass Grid.Q n A d (base∪marked) ≤ state.hard.pos s ∧
    -hardMass Grid.Q n A d (base∪marked) ≤ state.hard.neg s
  center : ∀ {d s : ℕ}, TerminalCell lo (base∪marked) d s → level ≤ s → ∀ up,
    signed Grid.Q n A d (jointWeight n A base marked weight (referenceResidual s)) up ≤
      state.center up s
  rightNeg : ∀ {d s : ℕ}, TerminalCell lo (base∪marked) d s → 2*level ≤ s →
    signed Grid.Q n A d (jointWeight n A base marked weight ((referenceResidual s:ℝ)+832)) false ≤
      state.rightNeg s

def State.seed (hard : Table) : State where
  hard := hard
  center := fun up s => linear (if up then referenceResidual s else -(referenceResidual s))
    (hard.pos s) (hard.neg s)
  rightNeg := fun s => linear (-(referenceResidual s+832)) (hard.pos s) (hard.neg s)

def State.right (state : State) (base : Table) (initial : Bool) (previous : ℤ) (s : ℕ) (up : Bool) : ℤ :=
  if up then
    if initial then linear (referenceResidual s+832) (state.hard.pos s) (state.hard.neg s)
    else rightUpper (referenceResidual s) previous (base.pos s) (state.hard.pos s)
      (state.hard.neg s) (state.center true s)
  else state.rightNeg s

private theorem empty_word_sound {n A d : ℕ} {base : Finset ℕ} (weight : ℕ → ℝ)
    (up : Bool) {a hp hn : ℤ}
    (pos : hardMass Grid.Q n A d base ≤ hp) (neg : -hardMass Grid.Q n A d base ≤ hn) :
    signed Grid.Q n A d (jointWeight n A base ∅ weight a) up ≤
      (linear (if up then a else -a) hp hn:ℝ) := by
  rw [signed_eq_hard,signed_empty]
  cases up
  · simp only [sign,Bool.false_eq_true,ite_false,neg_one_mul]
    have bound := linear_ge (c:=-a) pos neg
    push_cast at bound
    convert bound using 1 <;> ring
  · simp only [sign,ite_true,one_mul]
    exact linear_ge (c:=a) pos neg

theorem State.seed_sound {n A lo : ℕ} {base : Finset ℕ} (weight : ℕ → ℝ) {hard : Table}
    (bounded : ∀ {d s}, TerminalCell lo base d s →
      hardMass Grid.Q n A d base ≤ hard.pos s ∧ -hardMass Grid.Q n A d base ≤ hard.neg s) :
    State.Sound n A lo base ∅ weight 0 (State.seed hard) := by
  constructor
  · intro d s cell
    simpa only [union_empty,State.seed] using bounded (by simpa only [union_empty] using cell)
  · intro d s cell _ up
    obtain ⟨pos,neg⟩ := bounded (by simpa only [union_empty] using cell)
    exact empty_word_sound weight up pos neg
  · intro d s cell _
    obtain ⟨pos,neg⟩ := bounded (by simpa only [union_empty] using cell)
    have bound := empty_word_sound weight false (a:=referenceResidual s+832) pos neg
    simpa only [Int.cast_add,Int.cast_ofNat,State.seed,ite_eq_right Bool.false_ne_true] using bound

theorem State.right_sound {n A lo level d s : ℕ} {base marked : Finset ℕ} {weight : ℕ → ℝ}
    {state : State} (valid : state.Sound n A lo base marked weight level)
    (cell : TerminalCell lo (base∪marked) d s) (live : 2*level ≤ s)
    {baseTable : Table} {previous : ℤ} (initial : Bool) (empty : initial=true → marked=∅)
    (previous_nonneg : 0 ≤ previous) (prices : ∀ p∈marked,0 ≤ weight p ∧ weight p ≤ previous)
    (baseMass : hardMass Grid.Q n A d base ≤ baseTable.pos s) (up : Bool) :
    signed Grid.Q n A d (jointWeight n A base marked weight ((referenceResidual s:ℝ)+832)) up ≤
      state.right baseTable initial previous s up := by
  cases up
  · exact valid.rightNeg cell live
  · obtain ⟨pos,neg⟩ := valid.hard cell
    cases initial
    · simpa only [State.right,ite_true,ite_eq_right Bool.false_ne_true] using
        right_upper_sound weight previous_nonneg prices baseMass pos neg
          (valid.center cell (by omega) true)
    · have missing := empty rfl
      rw [missing,union_empty] at pos neg
      rw [missing]
      have bound := empty_word_sound weight true (a:=referenceResidual s+832) pos neg
      simpa only [Int.cast_add,Int.cast_ofNat,State.right,ite_true] using bound

#print axioms State.seed_sound
#print axioms State.right_sound

end OppermannP2.HalfTerminalFive
