import ResidualPlanes

namespace OppermannP2.CoupledLattice.Packed

open LegendreP2.FiniteSieve SimdWords Simd.Cache

def fieldBits : ℕ := 18
def fieldBase : ℕ := 2^fieldBits
def fieldBias : ℕ := 2^17

def Controls.toList (c : Controls α) : List α :=
  [c.nextUp, c.nextNeg, c.linearDrift, c.linearFallback, c.subtractDrift,
    c.subtractFallback, c.quadraticDrift, c.quadraticFallback]

def encodeFields : List ℤ → Option ℕ
  | [] => some 0
  | x::xs => do
    let shifted := x+(fieldBias:ℤ)
    if 0 ≤ shifted ∧ shifted.toNat < fieldBase then
      let remainder ← encodeFields xs
      return shifted.toNat + fieldBase * remainder
    else none

theorem encodeFields_get {values : List ℤ} {code j : ℕ} {x : ℤ}
    (hc : encodeFields values = some code) (hx : values[j]? = some x) :
    (code / fieldBase^j) % fieldBase = (x+(fieldBias:ℤ)).toNat ∧ 0 ≤ x+(fieldBias:ℤ) := by
  induction values generalizing code j with
  | nil => simp at hx
  | cons y ys ih =>
    unfold encodeFields at hc
    dsimp only at hc
    split at hc
    · rename_i inRange
      simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hc
      obtain ⟨rest, hr, rfl⟩ := hc
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
        subst x
        rw [pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt inRange.2]
        exact ⟨rfl,inRange.1⟩
      | succ j =>
        simp only [List.getElem?_cons_succ] at hx
        rw [pow_succ', ←Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by decide : 0 < fieldBase),
          Nat.div_eq_of_lt inRange.2, Nat.zero_add]
        exact ih hr hx
    · contradiction

def asLane (expect : ℕ → Controls ℤ) (i : ℕ) : ℤ :=
  match encodeFields (expect i).toList with
  | none => radix
  | some code => code

/-- Split the signed field at its small bias using the packed no-borrow
operations. The low side is subtracted from each word componentwise. -/
def splitField (count word : ℕ) : Option Words := do
  let cache := make count
  let zeroWord := splat count fieldBias
  let low ← cache.minimum word zeroWord
  let positive ← cache.sub word low
  let negative ← cache.sub zeroWord low
  return ⟨positive, negative⟩

theorem splitField_get {count word i : ℕ} {signs : Words} {x : ℤ} (hi : i<count)
    (read : digit word i = (x+(fieldBias:ℤ)).toNat) (range : 0 ≤ x+(fieldBias:ℤ))
    (h : splitField count word = some signs) :
    digit signs.up i = x.toNat ∧ digit signs.neg i = (-x).toNat := by
  simp only [splitField, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
  obtain ⟨low, hl, positive, hp, negative, hn, rfl⟩ := h
  rw [minimum_eq, min158_eq] at hl
  rw [sub_eq] at hp hn
  have lowRead := guardedMin_get hl hi
  have zeroRead : digit (splat count fieldBias) i = fieldBias := by
    rw [digit_splat _ _ _ (by decide), ite_eq_left hi]
  rw [zeroRead] at lowRead
  rw [(checkedSub_get hp i).2, (checkedSub_get hn i).2, lowRead, zeroRead]
  have exact : (digit word i:ℤ) = x+(fieldBias:ℤ) := by rw [read, Int.toNat_of_nonneg range]
  by_cases sign : 0 ≤ x
  · have ordered : fieldBias ≤ digit word i := by omega
    rw [min_eq_right ordered, Nat.sub_self]
    omega
  · have ordered : digit word i ≤ fieldBias := by omega
    rw [min_eq_left ordered, Nat.sub_self]
    omega

def checkField (count word j : ℕ) (coeff : Coefficients) : Bool :=
  masksValid count coeff.pos && masksValid count coeff.neg &&
    match splitField count (extract count word (fieldBits*j) fieldBits) with
    | none => false
    | some magnitudes =>
      (planeProduct (splat count 1) coeff.pos == magnitudes.up) &&
      (planeProduct (splat count 1) coeff.neg == magnitudes.neg)

theorem checkField_at {height count i j : ℕ} {expect : ℕ → Controls ℤ} {word : Words}
    {coeff : Coefficients} {x : ℤ}
    (fits : count ≤ 2^height) (hi : i<count) (hj : j<8)
    (written : (expect i).toList[j]? = some x)
    (tape : signedTape height count (asLane expect) = some word)
    (checked : checkField count word.up j coeff = true) : PlaneAt coeff i x := by
  simp only [checkField, Bool.and_eq_true, masksValid, decide_eq_true_eq] at checked
  obtain ⟨⟨⟨hp, mp⟩, ⟨hn, mn⟩⟩, output⟩ := checked
  have lane := (signedTape_get fits hi tape).1
  obtain ⟨code, available⟩ : ∃ code, encodeFields (expect i).toList = some code := by
    cases h : encodeFields (expect i).toList with
    | none =>
      have small := digit_lt word.up i
      simp only [asLane, h, Int.toNat_natCast] at lane
      omega
    | some code => exact ⟨code,rfl⟩
  have ⟨fieldRead, range⟩ := encodeFields_get available written
  have fieldFits : fieldBits*j+fieldBits ≤ width := by unfold width fieldBits; omega
  simp only [asLane, available, Int.toNat_natCast] at lane
  have digitRead : digit (extract count word.up (fieldBits*j) fieldBits) i = (x+(fieldBias:ℤ)).toNat := by
    rw [extract_get hi fieldFits, lane, ←show fieldBase^j = 2^(fieldBits*j) by simp [fieldBase, pow_mul]]
    exact fieldRead
  cases formed : splitField count (extract count word.up (fieldBits*j) fieldBits) with
  | none => simp [formed] at output
  | some signs =>
    simp only [formed, Bool.and_eq_true, beq_iff_eq] at output
    have read := splitField_get hi digitRead range formed
    have unitFits : SimdWords.fits count 80 (splat count 1) = true :=
      splat_fits _ _ _ (by decide) (by decide)
    have unit : digit (splat count 1) i = 1 := by simp [digit_splat _ _ _ (by decide : 1 < radix), hi]
    have positive := planeProduct_get (i:=i) unitFits hp
      (fun w hw => List.all_eq_true.mp mp w hw)
    have negative := planeProduct_get (i:=i) unitFits hn
      (fun w hw => List.all_eq_true.mp mn w hw)
    rw [unit, one_mul, output.1] at positive
    rw [unit, one_mul, output.2] at negative
    exact ⟨positive.symm.trans read.1, negative.symm.trans read.2⟩

def checkPacket (height count : ℕ) (masks : Controls Coefficients) (expect : ℕ → Controls ℤ) : Bool :=
  match signedTape height count (asLane expect) with
  | none => false
  | some word =>
    checkField count word.up 0 masks.nextUp &&
    checkField count word.up 1 masks.nextNeg &&
    checkField count word.up 2 masks.linearDrift &&
    checkField count word.up 3 masks.linearFallback &&
    checkField count word.up 4 masks.subtractDrift &&
    checkField count word.up 5 masks.subtractFallback &&
    checkField count word.up 6 masks.quadraticDrift &&
    checkField count word.up 7 masks.quadraticFallback

theorem checkPacket_at {height count i : ℕ} {masks : Controls Coefficients} {expect : ℕ → Controls ℤ}
    (fits : count ≤ 2^height) (hi : i<count)
    (checked : checkPacket height count masks expect = true) :
    ControlsAt masks i (expect i) := by
  unfold checkPacket at checked
  cases tape : signedTape height count (asLane expect) with
  | none => simp [tape] at checked
  | some words =>
    simp only [tape, Bool.and_eq_true, and_assoc] at checked
    obtain ⟨a,b,c,d,e,f,g,h⟩ := checked
    exact ⟨checkField_at fits hi (by decide) rfl tape a,
      checkField_at fits hi (by decide) rfl tape b,
      checkField_at fits hi (by decide) rfl tape c,
      checkField_at fits hi (by decide) rfl tape d,
      checkField_at fits hi (by decide) rfl tape e,
      checkField_at fits hi (by decide) rfl tape f,
      checkField_at fits hi (by decide) rfl tape g,
      checkField_at fits hi (by decide) rfl tape h⟩

end OppermannP2.CoupledLattice.Packed
