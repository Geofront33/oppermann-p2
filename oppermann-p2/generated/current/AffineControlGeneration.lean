import ResidualAffine

namespace OppermannP2.CoupledLattice.Packed

open LegendreP2.FiniteSieve SimdWords Simd.Cache
open LegendreP2.Joint.Packed (view)

def extractPlanes (count word : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | bits+1, offset => extract count word offset 1 :: extractPlanes count word bits (offset+1)

private theorem split_binary_digit (word bits : ℕ) :
    word % 2 + ((word/2)%2^bits)*2 = word %2^(bits+1) := by
  rw [pow_succ']
  let rest := word % (2*2^bits)
  have divided := Nat.mod_add_div rest 2
  have low : rest%2=word%2 := Nat.mod_mod_of_dvd _ (dvd_mul_right 2 (2^bits))
  have high : rest/2=(word/2)%2^bits := Nat.mod_mul_right_div_self _ _ _
  rw [low, high, Nat.mul_comm 2] at divided
  exact divided

theorem extractPlanes_get {count word bits offset i : ℕ} (hi : i<count) (fit : offset+bits≤width) :
    planeCoeff (extractPlanes count word bits offset) i = (digit word i / 2^offset)%2^bits := by
  induction bits generalizing offset with
  | zero => simp only [extractPlanes, planeCoeff, pow_zero, Nat.mod_one]
  | succ bits ih =>
    rw [extractPlanes, planeCoeff, extract_get hi (by omega), ih (by omega),
      pow_succ (2:ℕ) offset, ←Nat.div_div_eq_div_mul]
    simpa only [pow_one] using split_binary_digit (digit word i/2^offset) bits

def formMasks (count word : ℕ) : Option Coefficients := do
  let magnitudes ← (make count).parts word
  if fits count 18 magnitudes.1 && fits count 18 magnitudes.2 then
    return ⟨extractPlanes count magnitudes.1 18 0, extractPlanes count magnitudes.2 18 0⟩
  else none

theorem formMasks_at {count word i : ℕ} {masks : Coefficients} (hi : i<count)
    (computed : formMasks count word = some masks) : PlaneAt masks i (view word i) := by
  simp only [formMasks, bind, Option.bind_eq_some_iff] at computed
  obtain ⟨values, signed, formed⟩ := computed
  rw [parts_eq, LegendreP2.Joint.Packed.leanParts_eq] at signed
  have ⟨p, n⟩ := LegendreP2.Joint.Packed.parts_get signed hi
  split at formed
  · rename_i safe
    simp only [Bool.and_eq_true] at safe
    obtain ⟨posFit, negFit⟩ := safe
    cases formed
    unfold PlaneAt
    simp only [extractPlanes_get hi (by decide : 0+18≤width), pow_zero, Nat.div_one]
    rw [Nat.mod_eq_of_lt (fits_bound (by decide) posFit i),
      Nat.mod_eq_of_lt (fits_bound (by decide) negFit i), p, n]
    exact ⟨rfl,rfl⟩
  · contradiction

def formControls (center prev cap score : ℕ) : Option (Controls Coefficients) := do
  let words ← affineResidualWords center prev cap score
  let a ← formMasks latticeLength words.nextUp
  let b ← formMasks latticeLength words.nextNeg
  let c ← formMasks latticeLength words.linearDrift
  let d ← formMasks latticeLength words.linearFallback
  let e ← formMasks latticeLength words.subtractDrift
  let f ← formMasks latticeLength words.subtractFallback
  let g ← formMasks latticeLength words.quadraticDrift
  let h ← formMasks latticeLength words.quadraticFallback
  return ⟨a,b,c,d,e,f,g,h⟩

theorem formControls_at {center prev cap score i : ℕ} {masks : Controls Coefficients}
    (hi : i<latticeLength) (positive : 0<score)
    (formed : formControls center prev cap score = some masks) :
    ControlsAt masks i (stageResiduals center prev cap score i) := by
  unfold formControls at formed
  obtain ⟨words, hw, h⟩ := Option.bind_eq_some_iff.mp formed
  obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨d, hd, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨f, hf, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨g, hg, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨last, hlast, h⟩ := Option.bind_eq_some_iff.mp h
  cases Option.some.inj h
  rw [←affineResidualWords_get hi positive hw]
  exact ⟨formMasks_at hi ha, formMasks_at hi hb, formMasks_at hi hc,
    formMasks_at hi hd, formMasks_at hi he, formMasks_at hi hf,
    formMasks_at hi hg, formMasks_at hi hlast⟩

/-- Scalar group fields, hard words, and carry are filled by `actualInput`. -/
def controlOnly (masks : Controls Coefficients) : StepInput :=
  ⟨0,0,0,0,0,0,0,0,⟨0,0⟩,0,masks.nextUp,masks.nextNeg,
    ⟨⟨0,0⟩,masks.linearDrift,masks.linearFallback,0⟩,
    ⟨⟨0,0⟩,masks.subtractDrift,masks.subtractFallback,0⟩,
    ⟨⟨0,0⟩,masks.quadraticDrift,masks.quadraticFallback,0⟩⟩

theorem validCoefficients_of_formed {center prev cap : ℕ} {masks : Controls Coefficients} {g : Group}
    (positive : 0<g.score) (computed : formControls center prev cap g.score = some masks) :
    ∀ i<latticeLength, ValidCoefficients (controlOnly masks) i center prev cap g := by
  intro i hi
  have unpack : controlMasks (controlOnly masks)=masks := by cases masks; rfl
  apply ControlsAt.validCoefficients (input:=controlOnly masks) (g:=g)
  rw [unpack]
  exact formControls_at hi positive computed

#print axioms validCoefficients_of_formed

end OppermannP2.CoupledLattice.Packed
