import OppermannP2.HalfTerminalFivePacked

/-! Read a contiguous window of one affine offer column from a certified checkpoint. -/

namespace OppermannP2.HalfTerminalFive

open LegendreP2.FiniteSieve.SimdWords
open LegendreP2.Joint.Packed (view bias biasWord minimum_get)

def affineWindow (word first count : ℕ) : ℕ :=
  drop word first % radix^count

theorem digit_affineWindow {word first count j : ℕ} (inside : j < count) :
    digit (affineWindow word first count) j = digit word (first+j) := by
  have low : digit (drop word first % radix^count) j = digit (drop word first) j := by
    rw [digit_div, digit_div, ← pow_mul_pow_sub radix inside.le, Nat.mod_mul_right_div_self]
    apply Nat.mod_mod_of_dvd
    simpa using (pow_dvd_pow radix (by omega : 1 ≤ count-j))
  exact low.trans (digit_drop _ _ _)

private theorem digit_affine {center hard span count j : ℕ}
    (centerFits : fits count 80 center = true) (hardFits : fits count 80 hard = true)
    (spanFits : span < 2^16) :
    digit (center+hard*span) j = digit center j + digit hard j*span := by
  have hardBound (k : ℕ) : digit hard k * span ≤ 2^96 :=
    (Nat.mul_le_mul (fits_bound (by decide) hardFits k).le spanFits.le).trans (by decide)
  have noCarry (k : ℕ) (_ : k ≤ j) : digit hard k * span < radix :=
    (hardBound k).trans_lt (by decide)
  have totalFits (k : ℕ) (_ : k ≤ j) : digit center k + digit (hard*span) k < radix := by
    rw [digit_mul (fun t _ => (hardBound t).trans_lt (by decide))]
    refine (Nat.add_le_add (fits_bound (by decide) centerFits k).le (hardBound k)).trans_lt ?_
    decide
  rw [digit_add totalFits, digit_mul noCarry]

def affineSlice (state : PackedState) (first count span : ℕ) : Option ℕ :=
  let center := affineWindow state.center.a first count
  let hard := affineWindow state.hard.a first count
  if fits count 80 center && fits count 80 hard && decide (span < 2^16) then
    some (center + hard * span)
  else none

theorem affineSlice_sound {state : PackedState} {first count span j word : ℕ}
    (inside : j < count) (checked : affineSlice state first count span = some word) :
    state.read.center true (first+j) + (span:ℤ)*state.read.hard.pos (first+j) = view word j := by
  let center := affineWindow state.center.a first count
  let hard := affineWindow state.hard.a first count
  change (if fits count 80 center && fits count 80 hard && decide (span < 2^16)
      then some (center+hard*span) else none) = some word at checked
  split at checked
  case isFalse => contradiction
  rename_i bounds
  have laneBounds : (fits count 80 center = true ∧ fits count 80 hard = true) ∧ span < 2^16 := by
    simpa only [Bool.and_eq_true, decide_eq_true_eq] using bounds
  obtain ⟨⟨centerFits, hardFits⟩, spanFits⟩ := laneBounds
  obtain rfl := Option.some.inj checked
  change (digit state.center.a (first+j):ℤ) - 2^72 +
    (span:ℤ) * (digit state.hard.a (first+j):ℤ) = (digit (center+hard*span) j:ℤ) - 2^72
  rw [digit_affine centerFits hardFits spanFits, show digit center j = _ from digit_affineWindow inside,
    show digit hard j = _ from digit_affineWindow inside]
  push_cast
  ring

/-- Compare every offer in a slice to its outward-rounded fee times the denominator. -/
def checkAffineFees (actual fees denominator count : ℕ) : Bool :=
  fits count 80 (biasWord count) && fits count 80 fees && decide (denominator < 2^16) &&
    (guardedMin count actual (biasWord count + fees*denominator) == some actual)

theorem checkAffineFees_sound {actual fees denominator count j : ℕ} (inside : j < count)
    (checked : checkAffineFees actual fees denominator count = true) :
    view actual j ≤ ((digit fees j*denominator:ℕ):ℤ) := by
  obtain ⟨⟨⟨biasFits, feeFits⟩, denominatorFits⟩, check⟩ :
      ((fits count 80 (biasWord count) = true ∧ fits count 80 fees = true) ∧ denominator < 2^16) ∧
        guardedMin count actual (biasWord count + fees*denominator) = some actual := by
    simpa only [checkAffineFees, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] using checked
  have paid := minimum_get check inside
  have digitBias : digit (biasWord count) j = bias := by
    rw [biasWord, digit_splat _ _ _ (by decide), ite_eq_left inside]
  unfold view at *
  rw [digit_affine biasFits feeFits denominatorFits, digitBias] at paid
  push_cast at paid ⊢
  omega

#print axioms affineSlice_sound
#print axioms checkAffineFees_sound

end OppermannP2.HalfTerminalFive
