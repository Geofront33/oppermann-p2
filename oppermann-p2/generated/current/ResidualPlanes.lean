import DenseProjection
import CoupledSingleton

namespace OppermannP2.CoupledLattice.Packed

open LegendreP2 LegendreP2.FiniteSieve SimdWords Simd.Cache
open OppermannP2.HalfTerminalQuadratic (terminalHigh)
open OppermannP2.CoupledSingleton (anchor lowerWord affineWord round32)

def joinWords (count low high : ℕ) : ℕ :=
  blend count low (high <<< (width*count))

theorem joinWords_get (count low high i : ℕ) :
    digit (joinWords count low high) i = if i < count then digit low i else digit high (i-count) := by
  rw [joinWords, blend_eq, mix_get]
  by_cases small : i<count
  · rw [ite_eq_left small, ite_eq_left small]
  · rw [ite_eq_right small, ite_eq_right small]
    have split : i=count+(i-count) := by omega
    conv_lhs => rw [split, ←digit_drop]
    simp only [drop, Nat.shiftLeft_shiftRight]

/-- The leaves check that the exact signed coefficient fits in a field.
The two tapes are joined in a balanced tree, with zero padding. -/
def signedTape : ℕ → ℕ → (ℕ → ℤ) → Option Words
  | 0, count, f =>
    if count=0 then some ⟨0,0⟩ else
      let value := f 0
      if value.toNat < radix ∧ (-value).toNat < radix
      then some ⟨value.toNat, (-value).toNat⟩ else none
  | height+1, count, f =>
    if count=0 then some ⟨0,0⟩ else do
      let half := 2^height
      let low ← signedTape height (min count half) f
      let high ← signedTape height (count-half) (fun i => f (half+i))
      return ⟨joinWords half low.up high.up, joinWords half low.neg high.neg⟩

theorem signedTape_get {height count i : ℕ} {f : ℕ → ℤ} {words : Words}
    (fits : count ≤ 2^height) (hi : i<count) (h : signedTape height count f = some words) :
    digit words.up i = (f i).toNat ∧ digit words.neg i = (-f i).toNat := by
  induction height generalizing count i f words with
  | zero =>
    have nonempty : count ≠ 0 := by omega
    have first : i=0 := by simp only [pow_zero] at fits; omega
    simp only [signedTape, ite_eq_right nonempty] at h
    split at h
    · rename_i bounded
      cases h
      rw [first, digit_zero, digit_zero, Nat.mod_eq_of_lt bounded.1, Nat.mod_eq_of_lt bounded.2]
      exact ⟨rfl,rfl⟩
    · contradiction
  | succ height ih =>
    have nonempty : count ≠ 0 := by omega
    simp only [signedTape, ite_eq_right nonempty, bind, Option.bind_eq_some_iff,
      pure, Option.some.injEq] at h
    obtain ⟨low, hl, high, hh, rfl⟩ := h
    simp only [joinWords_get]
    by_cases left : i < 2^height
    · rw [ite_eq_left left, ite_eq_left left]
      exact ih (Nat.min_le_right ..) (lt_min hi left) hl
    · rw [ite_eq_right left, ite_eq_right left]
      have sub : i-2^height < count-2^height := by omega
      have available : count-2^height ≤ 2^height := by rw [pow_succ] at fits; omega
      simpa only [Nat.add_sub_of_le (Nat.le_of_not_gt left)] using ih available sub hh

def masksValid (count : ℕ) (masks : List ℕ) : Bool :=
  decide (masks.length ≤ 24) && masks.all (fits count 1)

def checkCoefficient (height count : ℕ) (coeff : Coefficients) (expect : ℕ → ℤ) : Bool :=
  masksValid count coeff.pos && masksValid count coeff.neg &&
    match signedTape height count expect with
    | none => false
    | some tape =>
      (planeProduct (splat count 1) coeff.pos == tape.up) &&
      (planeProduct (splat count 1) coeff.neg == tape.neg)

def PlaneAt (coeff : Coefficients) (i : ℕ) (expect : ℤ) : Prop :=
  planeCoeff coeff.pos i = expect.toNat ∧ planeCoeff coeff.neg i = (-expect).toNat

theorem checkCoefficient_at {height count i : ℕ} {coeff : Coefficients} {expect : ℕ → ℤ}
    (fits : count ≤ 2^height) (hi : i < count)
    (checked : checkCoefficient height count coeff expect = true) :
    PlaneAt coeff i (expect i) := by
  simp only [checkCoefficient, Bool.and_eq_true, masksValid, decide_eq_true_eq] at checked
  obtain ⟨⟨⟨hp, mp⟩, ⟨hn, mn⟩⟩, tape⟩ := checked
  cases result : signedTape height count expect with
  | none => simp [result] at tape
  | some words =>
    simp only [result, Bool.and_eq_true, beq_iff_eq] at tape
    have unitFits : SimdWords.fits count 80 (splat count 1) = true :=
      splat_fits _ _ _ (by decide) (by decide)
    have unit : digit (splat count 1) i = 1 := by simp [digit_splat _ _ _ (by decide : 1 < radix), hi]
    have positive := planeProduct_get (i:=i) unitFits hp
      (fun w hw => List.all_eq_true.mp mp w hw)
    have negative := planeProduct_get (i:=i) unitFits hn
      (fun w hw => List.all_eq_true.mp mn w hw)
    rw [unit, one_mul, tape.1] at positive
    rw [unit, one_mul, tape.2] at negative
    have value := signedTape_get fits hi result
    exact ⟨positive.symm.trans value.1, negative.symm.trans value.2⟩

structure Controls (α : Type) where
  nextUp : α
  nextNeg : α
  linearDrift : α
  linearFallback : α
  subtractDrift : α
  subtractFallback : α
  quadraticDrift : α
  quadraticFallback : α

def controlMasks (input : StepInput) : Controls Coefficients :=
  ⟨input.nextUp, input.nextNeg, input.linear.drift, input.linear.fallback,
   input.subtract.drift, input.subtract.fallback, input.quadratic.drift,
   input.quadratic.fallback⟩

def stageResiduals (center prev cap : ℤ) (score i : ℕ) : Controls ℤ :=
  let s := latticeAddress i
  let a := anchor center s
  let first := s+score
  let second := s+2*score
  let one := lowerWord a cap
  let two := affineWord a cap
  let ready (destination : ℕ) (word : ℤ) := if destination ≤ terminalHigh then word else 0
  ⟨a-cap, -a,
   ready first (one-anchor center (round32 first)), ready first (one-prev),
   ready first (-(a-cap-anchor center (round32 first))), ready first (-(a-cap)),
   ready second (two-anchor center (round32 second)), ready second (two-prev)⟩

def checkControls (height count : ℕ) (masks : Controls Coefficients) (expect : ℕ → Controls ℤ) : Bool :=
  checkCoefficient height count masks.nextUp (fun i => (expect i).nextUp) &&
  checkCoefficient height count masks.nextNeg (fun i => (expect i).nextNeg) &&
  checkCoefficient height count masks.linearDrift (fun i => (expect i).linearDrift) &&
  checkCoefficient height count masks.linearFallback (fun i => (expect i).linearFallback) &&
  checkCoefficient height count masks.subtractDrift (fun i => (expect i).subtractDrift) &&
  checkCoefficient height count masks.subtractFallback (fun i => (expect i).subtractFallback) &&
  checkCoefficient height count masks.quadraticDrift (fun i => (expect i).quadraticDrift) &&
  checkCoefficient height count masks.quadraticFallback (fun i => (expect i).quadraticFallback)

structure ControlsAt (masks : Controls Coefficients) (i : ℕ) (expect : Controls ℤ) : Prop where
  nextUp : PlaneAt masks.nextUp i expect.nextUp
  nextNeg : PlaneAt masks.nextNeg i expect.nextNeg
  linearDrift : PlaneAt masks.linearDrift i expect.linearDrift
  linearFallback : PlaneAt masks.linearFallback i expect.linearFallback
  subtractDrift : PlaneAt masks.subtractDrift i expect.subtractDrift
  subtractFallback : PlaneAt masks.subtractFallback i expect.subtractFallback
  quadraticDrift : PlaneAt masks.quadraticDrift i expect.quadraticDrift
  quadraticFallback : PlaneAt masks.quadraticFallback i expect.quadraticFallback

theorem checkControls_at {height count i : ℕ} {masks : Controls Coefficients} {expect : ℕ → Controls ℤ}
    (fits : count ≤ 2^height) (hi : i < count)
    (checked : checkControls height count masks expect = true) :
    ControlsAt masks i (expect i) := by
  simp only [checkControls, Bool.and_eq_true, and_assoc] at checked
  obtain ⟨a,b,c,d,e,f,g,h⟩ := checked
  exact ⟨checkCoefficient_at fits hi a, checkCoefficient_at fits hi b,
    checkCoefficient_at fits hi c, checkCoefficient_at fits hi d,
    checkCoefficient_at fits hi e, checkCoefficient_at fits hi f,
    checkCoefficient_at fits hi g, checkCoefficient_at fits hi h⟩

end OppermannP2.CoupledLattice.Packed
