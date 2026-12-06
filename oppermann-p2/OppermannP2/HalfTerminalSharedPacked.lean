import OppermannP2.HalfTerminalSharedWitness
import LegendreP2.JointTerminalFastExpr

/-! Check selected affine offers in packed address columns. The stored state
only needs to dominate the chosen offer on its indicated addresses. -/

namespace OppermannP2.HalfTerminalQuadratic.Shared.Packed

open LegendreP2 LegendreP2.FiniteSieve LegendreP2.FiniteSieve.SimdWords
open LegendreP2.Joint (linear)
open LegendreP2.Joint.Packed (Expr bias view)
open LegendreP2.Joint.Terminal.Machine (coords coords_get unitValue fastEval fastEval_get)

abbrev size : ℕ := 34176

structure Frame where
  upper : ℕ
  lower : ℕ
  marked : ℕ → Bool → ℕ

def Frame.hard (frame : Frame) : Table :=
  ⟨fun s => digit frame.upper s, fun s => -(digit frame.lower s:ℤ)⟩

def Frame.words (frame : Frame) : TerminalWords :=
  ⟨frame.hard, fun m s up => view (frame.marked m up) s⟩

def markSlot (first lane : ℕ) (up : Bool) : ℕ := first+2*lane+(if up then 0 else 1)

structure Input where
  base : Frame
  old : Frame
  next : Frame
  corrections : ℕ → ℕ
  coordinate : ℕ

def Input.regs (input : Input) (i : ℕ) : ℕ :=
  if i < 6 then
    match i with
    | 0 => input.old.upper
    | 1 => input.old.lower
    | 2 => input.base.upper
    | 3 => input.base.lower
    | 4 => input.next.upper
    | _ => input.next.lower
  else if i < 12 then input.old.marked ((i-6)/2) ((i-6)%2=0)
  else if i < 18 then input.next.marked ((i-12)/2) ((i-12)%2=0)
  else if 20 ≤ i then
    if i = 20 then input.coordinate else input.corrections (i-21)
  else 0

theorem old_mark {input : Input} {m s : ℕ} (small : m < 3) (up : Bool) :
    view (input.regs (markSlot 6 m up)) s = input.old.words.marks m s up := by
  interval_cases m <;> cases up <;> rfl

theorem next_mark {input : Input} {m s : ℕ} (small : m < 3) (up : Bool) :
    view (input.regs (markSlot 12 m up)) s = input.next.words.marks m s up := by
  interval_cases m <;> cases up <;> rfl

def residualExpr (trim m shift : ℕ) : Expr :=
  .sub (.num (33537-(trim:ℤ)+2*trim*m-shift)) .coord

theorem residualExpr_at (env : ℕ → ℕ → ℕ) (s trim m shift : ℕ) :
    unitValue env size s (residualExpr trim m shift) = Rebate.residual trim (s+shift) m := by
  simp only [residualExpr, unitValue, Rebate.residual, Nat.cast_add]
  ring

private def fallbackExpr (trim lane shift mass hardSlot : ℕ) (up : Bool) : Expr :=
  let residual := residualExpr trim lane shift
  if up then .add (.hard (.num mass) 2 3 shift)
    (.hard (.sub residual (.num mass)) hardSlot (hardSlot+1) shift)
  else .hard (.sub (.num 0) residual) hardSlot (hardSlot+1) shift

private theorem fallbackExpr_at {input : Input} (trim lane shift mass s : ℕ) (up : Bool) :
    (unitValue (fun i t => digit (input.regs i) t) size s (fallbackExpr trim lane shift mass 0 up) =
      fallback input.old.hard input.base.hard (s+shift) mass (Rebate.residual trim (s+shift) lane) up) ∧
    (unitValue (fun i t => digit (input.regs i) t) size s (fallbackExpr trim lane shift mass 4 up) =
      fallback input.next.hard input.base.hard (s+shift) mass (Rebate.residual trim (s+shift) lane) up) := by
  have nonneg : (0:ℤ) ≤ mass := Int.natCast_nonneg _
  cases up <;> simp [fallbackExpr, unitValue, residualExpr_at, fallback, linear, nonneg, Input.regs, Frame.hard]

def translateExpr (trim source destination : ℕ) (up : Bool) : Expr :=
  let drift : ℤ := 2*(trim:ℤ)*((destination:ℤ)-source)
  .add (.get (markSlot 12 source up) 0) (.hard (.num (if up then drift else -drift)) 4 5 0)

theorem translateExpr_at {input : Input} {source destination s : ℕ} (small : source < 3) (live : s < size)
    (trim : ℕ) (up : Bool) : unitValue (fun i t => digit (input.regs i) t) size s
      (translateExpr trim source destination up) = shiftMark trim s source destination input.next.words up := by
  simp only [translateExpr, shiftMark, unitValue, Nat.add_zero, ite_eq_left live]
  rw [← view, next_mark small up]
  rfl

def maskedLe (candidate cap mask : ℕ) : Bool :=
  let relevant := candidate &&& mask
  guardedMin size relevant cap == some relevant

theorem maskedLe_at {candidate cap mask s : ℕ} (live : s < size) (used : digit mask s = radix-1)
    (checked : maskedLe candidate cap mask = true) : view candidate s ≤ view cap s := by
  have bound := guardedMin_get (beq_iff_eq.mp checked) live
  have retained : digit (candidate &&& mask) s = digit candidate s := by
    rw [digit_and, used]
    change digit candidate s &&& (2^width-1) = digit candidate s
    rw [Nat.and_two_pow_sub_one_eq_mod]
    change digit candidate s % radix = digit candidate s
    exact Nat.mod_eq_of_lt (digit_lt _ _)
  rw [retained] at bound
  exact sub_le_sub_right (by exact_mod_cast min_eq_left_iff.mp bound.symm) _

def checkExpr (input : Input) (m : ℕ) (up : Bool) (expr : Expr) (mask : ℕ) : Bool :=
  match fastEval size input.regs expr with
  | none => false
  | some word => maskedLe word (input.next.marked m up) mask

theorem checkExpr_at {input : Input} {s m mask : ℕ} {up : Bool} {expr : Expr} (live : s < size)
    (coordinates : input.coordinate = coords) (used : digit mask s = radix-1)
    (checked : checkExpr input m up expr mask = true) :
    unitValue (fun i t => digit (input.regs i) t) size s expr ≤ input.next.words.marks m s up := by
  unfold checkExpr at checked
  split at checked
  next => contradiction
  next word evaluated =>
    have coordinate : view (input.regs 20) s = s := by
      change view input.coordinate s = s
      rw [coordinates, coords_get live]
    rw [← fastEval_get input.regs expr le_rfl live coordinate evaluated]
    exact maskedLe_at live used checked

def checkFallback (input : Input) (trim m : ℕ) (up : Bool) (g : Group) (mask : ℕ) : Bool :=
  checkExpr input m up (fallbackExpr trim m 0 (g.score-2*trim) 4 up) mask

theorem checkFallback_at {input : Input} {trim Q level cap M s m mask : ℕ} {up initial : Bool} {g : Group}
    (live : s < size) (coordinates : input.coordinate = coords) (used : digit mask s = radix-1)
    (checked : checkFallback input trim m up g mask = true) :
    MarkOffer.fallback.checked trim Q level cap M s m input.old.words input.next.words input.base.hard initial up g := by
  have bound := checkExpr_at live coordinates used checked
  rw [(fallbackExpr_at (input:=input) trim m 0 (g.score-2*trim) s up).2, Nat.add_zero] at bound
  exact bound

def checkTranslation (input : Input) (trim source m : ℕ) (up : Bool) (mask : ℕ) : Bool :=
  checkExpr input m up (translateExpr trim source m up) mask

theorem checkTranslation_at {input : Input} {trim Q level cap M s source m mask : ℕ} {up initial : Bool}
    {g : Group} (earlier : source < m) (small : m < 3) (live : s < size) (coordinates : input.coordinate = coords)
    (used : digit mask s = radix-1)
    (checked : checkTranslation input trim source m up mask = true) :
    (MarkOffer.translate source).checked trim Q level cap M s m input.old.words input.next.words input.base.hard initial up g := by
  refine ⟨earlier, ?_⟩
  have bound := checkExpr_at live coordinates used checked
  rw [translateExpr_at (earlier.trans small) live] at bound
  exact bound

#print axioms checkFallback_at
#print axioms checkTranslation_at

end OppermannP2.HalfTerminalQuadratic.Shared.Packed
