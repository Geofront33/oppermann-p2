import AffineControlGeneration
import ExtendedLattice

/-! The same packed residual arithmetic for a stride-32 lattice of variable length. -/

namespace OppermannP2.CoupledLattice.Packed.Extended

open LegendreP2.FiniteSieve SimdWords Simd.Cache
open LegendreP2.Joint.Packed (biasWord view)
open CoupledSingleton (anchor lowerWord affineWord)
open FiniteFeeChord (latticeTop)

def packedAddresses (last : ℕ) : ℕ := joinWords (last+1) (ordinals 11*32) (latticeTop last)

theorem packedAddresses_get {last i : ℕ} (capacity : last+1 ≤ 2^11)
    (hi : i<FiniteFeeChord.latticeLength last) :
    digit (packedAddresses last) i = FiniteFeeChord.latticeAddress last i := by
  have topFits : latticeTop last < radix := by
    unfold latticeTop at *
    exact (show 32*last+31≤65535 by omega).trans_lt (by decide)
  rw [packedAddresses, joinWords_get, FiniteFeeChord.latticeAddress]
  by_cases regular : i≤last
  · have small : i<2^11 := (Nat.lt_succ_of_le regular).trans_le capacity
    rw [ite_eq_left (Nat.lt_succ_of_le regular), ite_eq_left regular,
      digit_mul (fun j hj => by
        have before := hj.trans_lt small
        rw [ordinals_get (by decide) before]
        exact (Nat.mul_le_mul_right 32 before.le).trans_lt (by decide)), ordinals_get (by decide) small]
    omega
  · rw [ite_eq_right (by omega : ¬ i<last+1), ite_eq_right regular,
      show i-(last+1)=0 by unfold FiniteFeeChord.latticeLength at hi; omega,
      digit_zero, Nat.mod_eq_of_lt topFits]

def roundAddress (last s : ℕ) : ℕ := min (latticeTop last) (32*((s+31)/32))

def roundedWord (last offset : ℕ) : Option ℕ := do
  let count := FiniteFeeChord.latticeLength last
  let shift := 32*((offset+31)/32)
  if shift < radix then
    let moved ← (make count).add (packedAddresses last) (splat count shift)
    (make count).minimum moved (splat count (latticeTop last))
  else none

theorem roundedWord_get {last offset word i : ℕ} (capacity : last+1 ≤ 2^11)
    (hi : i<FiniteFeeChord.latticeLength last) (checked : roundedWord last offset = some word) :
    digit word i = roundAddress last (FiniteFeeChord.latticeAddress last i+offset) := by
  have topFits : latticeTop last < radix :=
    (show latticeTop last ≤ 65535 by unfold latticeTop; omega).trans_lt (by decide)
  unfold roundedWord at checked
  dsimp only at checked
  split at checked
  · rename_i small
    simp only [bind, Option.bind_eq_some_iff] at checked
    obtain ⟨moved, plus, chosen⟩ := checked
    rw [add_eq] at plus
    rw [minimum_digit chosen hi, checkedAdd_get plus i, packedAddresses_get capacity hi,
      digit_splat _ _ _ small, ite_eq_left hi, digit_splat _ _ _ topFits, ite_eq_left hi]
    unfold roundAddress FiniteFeeChord.latticeAddress
    by_cases regular : i≤last
    · rw [ite_eq_left regular,
        show (32*i+offset+31)/32 = i+(offset+31)/32 by omega, Nat.mul_add, min_comm]
    · rw [ite_eq_right regular, min_eq_right (by omega), min_eq_left (by unfold latticeTop; omega)]
  · contradiction

private def anchorWord (count center addresses : ℕ) : Option ℕ :=
  if center < 2^80 then wordOffset count (splat count center) addresses else none

private theorem anchorWord_get {count center addresses word i : ℕ} (hi : i<count)
    (checked : anchorWord count center addresses = some word) :
    view word i = (center:ℤ)-digit addresses i := by
  unfold anchorWord at checked
  split at checked
  · rename_i small
    rw [wordOffset_get checked hi, digit_splat _ _ _ (small.trans (by decide)), ite_eq_left hi]
  · contradiction

private def lowerTargetWord (count a aMinusCap : ℕ) : Option ℕ := do
  let half ← wordCeil count false a
  let chosen ← wordMax count aMinusCap half
  wordMax count (biasWord count) chosen

private theorem lowerTargetWord_get {count a aMinusCap word i : ℕ} {cap : ℤ} (hi : i<count)
    (same : view aMinusCap i = view a i-cap) (checked : lowerTargetWord count a aMinusCap = some word) :
    view word i = lowerWord (view a i) cap := by
  simp only [lowerTargetWord, bind, Option.bind_eq_some_iff] at checked
  obtain ⟨half, read, mid, picked, final⟩ := checked
  rw [wordMax_get final hi, wordMax_get picked hi, wordCeil_get read hi, same]
  have zero : view (biasWord count) i=0 := by rw [view, bias_get hi, sub_self]
  rw [zero]
  rfl

private def quadraticTargetWord (count a aMinusCap cap : ℕ) : Option ℕ := do
  let twoA ← (make count).signedAdd a a
  let triple ← wordConstant count (3*cap)
  let once ← wordConstant count cap
  let numerator ← wordSub count twoA triple
  let residual ← wordSub count aMinusCap once
  let first ← wordCeil count true aMinusCap
  let second ← wordCeil count true numerator
  let two ← wordMax count second residual
  let three ← wordMax count first two
  wordMax count (biasWord count) three

private theorem quadraticTargetWord_get {count a aMinusCap cap word i : ℕ} (hi : i<count)
    (same : view aMinusCap i = view a i-(cap:ℤ))
    (checked : quadraticTargetWord count a aMinusCap cap = some word) :
    view word i = affineWord (view a i) cap := by
  simp only [quadraticTargetWord, bind, Option.bind_eq_some_iff] at checked
  obtain ⟨two, htwo, triple, htriple, once, honce, numerator, hnum, residual, hres,
    first, hf, second, hs, pair, hp, combined, hc, final⟩ := checked
  have zero : view (biasWord count) i=0 := by rw [view, bias_get hi, sub_self]
  rw [wordMax_get final hi, wordMax_get hc hi, wordMax_get hp hi, wordCeil_get hf hi,
    wordCeil_get hs hi, wordSub_get hnum hi, wordSub_get hres hi, signedAdd_view htwo hi,
    wordConstant_get htriple hi, wordConstant_get honce hi, same, zero]
  unfold affineWord
  have twice : view a i+view a i = 2*view a i := by omega
  have capDiff : view a i-(cap:ℤ)-(cap:ℤ) = view a i-2*(cap:ℤ) := by omega
  rw [twice, capDiff, Nat.cast_mul, Nat.cast_ofNat]
  rfl

private def activeWord (last offset word : ℕ) : ℕ :=
  blend (FiniteFeeChord.livePrefix last offset) word (biasWord (FiniteFeeChord.latticeLength last))

private theorem activeWord_get {last offset word i : ℕ} (hi : i<FiniteFeeChord.latticeLength last)
    (positive : 0<offset) :
    view (activeWord last offset word) i =
      if FiniteFeeChord.latticeAddress last i+offset≤latticeTop last then view word i else 0 := by
  have zero : view (biasWord (FiniteFeeChord.latticeLength last)) i=0 := by rw [view, bias_get hi, sub_self]
  simp only [activeWord, blend_view, zero, FiniteFeeChord.livePrefix_exact positive]

def stageResiduals (last : ℕ) (center prev cap : ℤ) (score i : ℕ) : Controls ℤ :=
  let s := FiniteFeeChord.latticeAddress last i
  let a := anchor center s
  let first := s+score
  let second := s+2*score
  let one := lowerWord a cap
  let two := affineWord a cap
  let ready (destination : ℕ) (word : ℤ) := if destination ≤ latticeTop last then word else 0
  ⟨a-cap, -a,
   ready first (one-anchor center (roundAddress last first)), ready first (one-prev),
   ready first (-(a-cap-anchor center (roundAddress last first))), ready first (-(a-cap)),
   ready second (two-anchor center (roundAddress last second)), ready second (two-prev)⟩

def affineResidualWords (last center prev cap score : ℕ) : Option (Controls ℕ) := do
  let count := FiniteFeeChord.latticeLength last
  let a ← anchorWord count center (packedAddresses last)
  let previous ← wordConstant count prev
  let capWord ← wordConstant count cap
  let aMinusCap ← wordSub count a capWord
  let negA ← wordNeg count a
  let firstAddr ← roundedWord last score
  let secondAddr ← roundedWord last (2*score)
  let firstAnchor ← anchorWord count center firstAddr
  let secondAnchor ← anchorWord count center secondAddr
  let low ← lowerTargetWord count a aMinusCap
  let high ← quadraticTargetWord count a aMinusCap cap
  let linearDrift ← wordSub count low firstAnchor
  let linearFallback ← wordSub count low previous
  let subtractDrift ← wordSub count firstAnchor aMinusCap
  let subtractFallback ← wordNeg count aMinusCap
  let quadraticDrift ← wordSub count high secondAnchor
  let quadraticFallback ← wordSub count high previous
  return ⟨aMinusCap, negA,
    activeWord last score linearDrift, activeWord last score linearFallback,
    activeWord last score subtractDrift, activeWord last score subtractFallback,
    activeWord last (2*score) quadraticDrift, activeWord last (2*score) quadraticFallback⟩

theorem affineResidualWords_get {last center prev cap score i : ℕ} {words : Controls ℕ}
    (capacity : last+1 ≤ 2^11) (hi : i<FiniteFeeChord.latticeLength last) (positive : 0<score)
    (computed : affineResidualWords last center prev cap score = some words) :
    controlValues words i = stageResiduals last center prev cap score i := by
  unfold affineResidualWords at computed
  obtain ⟨a, ha, rest⟩ := Option.bind_eq_some_iff.mp computed
  obtain ⟨previous, hprev, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨capWord, hcap, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨aMinusCap, hminus, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨negA, hnegA, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨firstAddr, hfirst, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨secondAddr, hsecond, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨firstAnchor, hfirstA, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨secondAnchor, hsecondA, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨low, hlow, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨high, hhigh, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨linearDrift, hld, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨linearFallback, hlf, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨subtractDrift, hsd, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨subtractFallback, hsf, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨quadraticDrift, hqd, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨quadraticFallback, hqf, rest⟩ := Option.bind_eq_some_iff.mp rest
  cases Option.some.inj rest
  have aValue : view a i = anchor center (FiniteFeeChord.latticeAddress last i) := by
    rw [anchorWord_get hi ha, packedAddresses_get capacity hi]; rfl
  have aMinus : view aMinusCap i = view a i-(cap:ℤ) := by
    rw [wordSub_get hminus hi, wordConstant_get hcap hi]
  have firstValue : view firstAnchor i = anchor center (roundAddress last (FiniteFeeChord.latticeAddress last i+score)) := by
    rw [anchorWord_get hi hfirstA, roundedWord_get capacity hi hfirst]; rfl
  have secondValue : view secondAnchor i = anchor center (roundAddress last (FiniteFeeChord.latticeAddress last i+2*score)) := by
    rw [anchorWord_get hi hsecondA, roundedWord_get capacity hi hsecond]; rfl
  have twoPositive : 0<2*score := by omega
  simp only [controlValues, stageResiduals, activeWord_get hi positive, activeWord_get hi twoPositive,
    wordSub_get hld hi, wordSub_get hlf hi, wordSub_get hsd hi, wordNeg_get hsf hi,
    wordSub_get hqd hi, wordSub_get hqf hi, wordNeg_get hnegA hi, wordConstant_get hprev hi,
    lowerTargetWord_get hi aMinus hlow, quadraticTargetWord_get hi aMinus hhigh, aMinus, aValue,
    firstValue, secondValue, neg_sub]

def formControls (last center prev cap score : ℕ) : Option (Controls Coefficients) := do
  let words ← affineResidualWords last center prev cap score
  let count := FiniteFeeChord.latticeLength last
  let a ← formMasks count words.nextUp
  let b ← formMasks count words.nextNeg
  let c ← formMasks count words.linearDrift
  let d ← formMasks count words.linearFallback
  let e ← formMasks count words.subtractDrift
  let f ← formMasks count words.subtractFallback
  let g ← formMasks count words.quadraticDrift
  let h ← formMasks count words.quadraticFallback
  return ⟨a,b,c,d,e,f,g,h⟩

theorem formControls_at {last center prev cap score i : ℕ} {masks : Controls Coefficients}
    (capacity : last+1 ≤ 2^11) (hi : i<FiniteFeeChord.latticeLength last) (positive : 0<score)
    (computed : formControls last center prev cap score = some masks) :
    ControlsAt masks i (stageResiduals last center prev cap score i) := by
  simp only [formControls, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at computed
  obtain ⟨words, hw, a, ha, b, hb, c, hc, d, hd, e, he, f, hf, g, hg, h, hh, rfl⟩ := computed
  rw [←affineResidualWords_get capacity hi positive hw]
  exact ⟨formMasks_at hi ha, formMasks_at hi hb, formMasks_at hi hc,
    formMasks_at hi hd, formMasks_at hi he, formMasks_at hi hf, formMasks_at hi hg, formMasks_at hi hh⟩

theorem formControls_original (center prev cap score : ℕ) :
    formControls 1063 center prev cap score = Packed.formControls center prev cap score := rfl

/-- The scalar coefficients needed at the root and at each live child. -/
structure ValidCoefficients (last : ℕ) (control : StepInput) (i : ℕ) (center prev cap : ℤ) (g : Group) : Prop where
  upper : CoefficientAt i control.nextUp (anchor center (FiniteFeeChord.latticeAddress last i)-cap)
  negative : CoefficientAt i control.nextNeg (-anchor center (FiniteFeeChord.latticeAddress last i))
  first : FiniteFeeChord.latticeAddress last i+g.score≤latticeTop last →
    let s := FiniteFeeChord.latticeAddress last i
    let target := lowerWord (anchor center s) cap
    CoefficientAt i control.linear.drift (target-anchor center (roundAddress last (s+g.score))) ∧
      CoefficientAt i control.linear.fallback (target-prev)
  subtract : FiniteFeeChord.latticeAddress last i+2*g.score≤latticeTop last →
    let s := FiniteFeeChord.latticeAddress last i
    let target := anchor center s-cap
    CoefficientAt i control.subtract.drift (-(target-anchor center (roundAddress last (s+g.score)))) ∧
      CoefficientAt i control.subtract.fallback (-target)
  second : FiniteFeeChord.latticeAddress last i+2*g.score≤latticeTop last →
    let s := FiniteFeeChord.latticeAddress last i
    let target := affineWord (anchor center s) cap
    CoefficientAt i control.quadratic.drift (target-anchor center (roundAddress last (s+2*g.score))) ∧
      CoefficientAt i control.quadratic.fallback (target-prev)

theorem validCoefficients_of_residuals {last i : ℕ} {control : StepInput} {center prev cap : ℤ} {g : Group}
    (read : ControlsAt (controlMasks control) i (stageResiduals last center prev cap g.score i)) :
    ValidCoefficients last control i center prev cap g := by
  refine ⟨read.nextUp, read.nextNeg, ?_, ?_, ?_⟩
  · intro live
    constructor
    · simpa only [controlMasks, stageResiduals, ite_eq_left live, PlaneAt, CoefficientAt] using read.linearDrift
    · simpa only [controlMasks, stageResiduals, ite_eq_left live, PlaneAt, CoefficientAt] using read.linearFallback
  · intro live
    have first : FiniteFeeChord.latticeAddress last i+g.score ≤ latticeTop last := by omega
    constructor
    · simpa only [controlMasks, stageResiduals, ite_eq_left first, PlaneAt, CoefficientAt] using read.subtractDrift
    · simpa only [controlMasks, stageResiduals, ite_eq_left first, PlaneAt, CoefficientAt] using read.subtractFallback
  · intro live
    constructor
    · simpa only [controlMasks, stageResiduals, ite_eq_left live, PlaneAt, CoefficientAt] using read.quadraticDrift
    · simpa only [controlMasks, stageResiduals, ite_eq_left live, PlaneAt, CoefficientAt] using read.quadraticFallback

theorem validCoefficients_of_formed {last center prev cap : ℕ} {masks : Controls Coefficients} {g : Group}
    (capacity : last+1 ≤ 2^11) (positive : 0<g.score)
    (computed : formControls last center prev cap g.score = some masks) :
    ∀ i<FiniteFeeChord.latticeLength last, ValidCoefficients last (controlOnly masks) i center prev cap g := by
  intro i hi
  apply validCoefficients_of_residuals
  have unpack : controlMasks (controlOnly masks)=masks := by cases masks; rfl
  rw [unpack]
  exact formControls_at capacity hi positive computed

#print axioms affineResidualWords_get
#print axioms formControls_at
#print axioms validCoefficients_of_formed

end OppermannP2.CoupledLattice.Packed.Extended
