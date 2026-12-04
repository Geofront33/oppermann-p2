import OppermannP2.HalfTerminalQuadraticPackedThird
import OppermannP2.HalfTerminalQuadraticOrdinaryPackedContinuation
import OppermannP2.HalfTerminalQuadraticPackedGeometry

/-! An order-two offer above the four old residuals needs only direct translates. -/

namespace OppermannP2.HalfTerminalQuadratic.PackedAbove

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint (linear)
open LegendreP2.Joint.Packed (Expr bias scalarTerm)
open LegendreP2.Joint.Terminal.Machine (unitValue)
open PackedProgram (slot)
open private translatedOffer channelOffers from OppermannP2.HalfTerminalQuadraticRebatedAdvance

set_option Elab.async false
set_option maxRecDepth 55000
set_option maxHeartbeats 0

structure Reads (env : ℕ → ℕ → ℕ) (count : ℕ) (old : TerminalWords) : Prop where
  hard : ∀ s < count, (env 0 s:ℤ)=old.hard.pos s ∧ -(env 1 s:ℤ)=old.hard.neg s
  mark : ∀ m < 4, ∀ s < count, ∀ up, (env (slot m up) s:ℤ)-bias=old.marks m s up

def residual (trim m shift : ℕ) : Expr :=
  .sub (.num (33537-(trim:ℤ)+2*trim*m-shift)) .coord

theorem residual_at (env : ℕ → ℕ → ℕ) (count s trim m shift : ℕ) :
    unitValue env count s (residual trim m shift) = Rebate.residual trim (s+shift) m := by
  simp only [residual,unitValue,Rebate.residual,Nat.cast_add]
  ring

def translate (trim m shift : ℕ) (target : Expr) (up : Bool) : Expr :=
  let base := residual trim m shift
  let drift := if up then .sub target base else .sub base target
  .add (.get (slot m up) shift) (.hard drift 0 1 shift)

theorem translate_at {env : ℕ → ℕ → ℕ} {count s trim m shift value : ℕ} {old : TerminalWords} {e : Expr}
    (reads : Reads env count old) (whereAt : s+shift<count) (channel : m<4)
    (target : unitValue env count s e = value) (up : Bool) :
    unitValue env count s (translate trim m shift e up) =
      translatedOffer trim old.hard old.marks (s+shift) m value up := by
  cases up <;> simp only [translate,translatedOffer,unitValue,residual_at,ite_eq_left whereAt,
    Bool.false_eq_true,ite_false,ite_true,reads.mark m channel _ whereAt,reads.hard _ whereAt,
    target,neg_sub]

def above (trim level shift : ℕ) (target : Expr) (up : Bool) : Expr :=
  let seed := if up then translate trim 0 shift target true else
    .least (.num 0) (.hard (.sub (.num 0) target) 0 1 shift)
  (List.range 4).foldl (fun offer m =>
    .least offer (.left ((m+1)*level-shift) seed (translate trim m shift target up))) seed

private theorem available {s shift level m : ℕ} (positive : 0 < level) (beginning : level ≤ s+shift)
    (small : m<4) :
    (¬s < (m+1)*level-shift) ↔ m≤TerminalWords.lastChannel false level (s+shift) := by
  have one : 1≤(s+shift)/level := (Nat.le_div_iff_mul_le positive).2 (by omega)
  have divide_iff : (m+1)≤(s+shift)/level ↔ (m+1)*level ≤ s+shift := Nat.le_div_iff_mul_le positive
  simp only [TerminalWords.lastChannel,Bool.false_eq_true,ite_false,le_min_iff]
  omega

private theorem no_interpolation {trim addr target m last : ℕ} {old : TerminalWords} {up : Bool}
    (bounded : last ≤ 3) (aboveAll : Rebate.residual trim addr 3 < target) :
    channelOffers trim old.hard old.marks addr last target up m =
      [translatedOffer trim old.hard old.marks addr m target up] := by
  unfold channelOffers
  rw [ite_eq_right]
  intro hit
  have pos : ((2*trim*(m+1):ℕ):ℤ) ≤ ((2*trim*3:ℕ):ℤ) :=
    Int.ofNat_le.mpr (Nat.mul_le_mul_left _ (by omega))
  unfold Rebate.residual at *
  push_cast at aboveAll hit pos
  exact (not_le_of_gt (lt_of_le_of_lt (by linarith only [pos]) aboveAll)) hit.2.2

theorem above_at {env : ℕ → ℕ → ℕ} {count s trim level shift value : ℕ} {old : TerminalWords} {e : Expr}
    (reads : Reads env count old) (room : s+shift<count) (positive : 0 < level) (beginning : level ≤ s+shift)
    (geometry : Rebate.residual trim (s+shift) 3 < value)
    (target : unitValue env count s e = value) (up : Bool) :
    unitValue env count s (above trim level shift e up) = Rebate.readAt trim old false level (s+shift) value up := by
  let last := TerminalWords.lastChannel false level (s+shift)
  let move (m : ℕ) := translatedOffer trim old.hard old.marks (s+shift) m value up
  let cap : ℤ := if up then move 0 else min 0 (linear (-(value:ℤ))
    (old.hard.pos (s+shift)) (old.hard.neg (s+shift)))
  let seed := if up then translate trim 0 shift e true else
    Expr.least (.num 0) (.hard (.sub (.num 0) e) 0 1 shift)
  let join (offer : Expr) (m : ℕ) :=
    Expr.least offer (.left ((m+1)*level-shift) seed (translate trim m shift e up))
  let pick (offer : ℤ) (m : ℕ) := if m ≤ last then min offer (move m) else offer
  have seeded : unitValue env count s seed = cap := by
    cases up
    · simp only [seed,cap, Bool.false_eq_true, ite_false, unitValue, target, zero_sub,
        (reads.hard _ room).1, (reads.hard _ room).2]
    · simpa only [seed,cap, ite_true, move] using translate_at reads room (m:=0) (by decide) target true
  have advance (offer : Expr) (m : ℕ) (small : m<4) (beforeCap : unitValue env count s offer ≤ cap) :
      unitValue env count s (join offer m) = pick (unitValue env count s offer) m := by
    unfold join pick
    simp only [unitValue]
    by_cases before : s<(m+1)*level-shift
    · rw [ite_eq_left before,ite_eq_right (fun h => (available positive beginning small).2 h before),
        seeded, min_eq_left beforeCap]
    · rw [ite_eq_right before,ite_eq_left ((available positive beginning small).1 before),
        translate_at reads room small target]
  have capped (offer : Expr) (m : ℕ) (beforeCap : unitValue env count s offer ≤ cap) :
      unitValue env count s (join offer m) ≤ cap := by
    change min (unitValue env count s offer) _ ≤ cap
    exact (min_le_left _ _).trans beforeCap
  have fold (indices : List ℕ) (fitted : ∀ i∈indices, i<4) (offer : Expr)
      (beforeCap : unitValue env count s offer ≤ cap) :
      unitValue env count s (indices.foldl join offer) = indices.foldl pick (unitValue env count s offer) := by
    induction indices generalizing offer with
    | nil => rfl
    | cons i rest ih =>
      simp only [List.foldl_cons]
      rw [ih (fun k hk => fitted k (List.mem_cons_of_mem _ hk)) _ (capped offer i beforeCap),
        advance offer i (fitted i (by simp)) beforeCap]
  have bounded : last ≤ 3 := min_le_left _ _
  have lists (entries : List ℕ) :
      entries.flatMap (channelOffers trim old.hard old.marks (s+shift) last value up) =
        entries.map move := by
    induction entries with
    | nil => rfl
    | cons i rest ih =>
      rw [List.flatMap_cons, List.map_cons, no_interpolation bounded geometry, ih]
      rfl
  unfold above Rebate.readAt Rebate.signedWordAt
  change unitValue env count s ((List.range 4).foldl join _) =
    ((List.range (last+1)).flatMap _).foldl min cap
  rw [fold (List.range 4) (fun _ => List.mem_range.mp) seed seeded.le, seeded, lists]
  have cases : last=0 ∨ last=1 ∨ last=2 ∨ last=3 := by omega
  rcases cases with h|h|h|h <;> simp [pick, h, List.range_succ, List.foldl_cons, min_assoc]

#print axioms above_at

end OppermannP2.HalfTerminalQuadratic.PackedAbove
