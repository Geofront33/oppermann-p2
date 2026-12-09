import ResidualAffineOps
import ResidualInput

namespace OppermannP2.CoupledLattice.Packed

open LegendreP2 LegendreP2.FiniteSieve SimdWords Simd.Cache
open LegendreP2.Joint.Packed (bias biasWord view)
open HalfTerminalQuadratic (terminalHigh)
open CoupledSingleton (anchor lowerWord affineWord round32)

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 10000000

def roundedWord (offset : ℕ) : Option ℕ := do
  let cache := make latticeLength
  let shift := 32*((offset+31)/32)
  if shift < radix then
    let moved ← cache.add packedAddresses (splat latticeLength shift)
    cache.minimum moved (splat latticeLength terminalHigh)
  else none

theorem roundedWord_get {offset result i : ℕ} (hi : i<latticeLength)
    (h : roundedWord offset = some result) :
    digit result i = round32 (latticeAddress i+offset) := by
  unfold roundedWord at h
  dsimp only at h
  split at h
  · rename_i small
    simp only [bind, Option.bind_eq_some_iff] at h
    obtain ⟨moved, plus, chosen⟩ := h
    rw [add_eq] at plus
    have shiftRead : digit (splat latticeLength (32*((offset+31)/32))) i=32*((offset+31)/32) := by
      rw [digit_splat _ _ _ small, ite_eq_left hi]
    have topRead : digit (splat latticeLength terminalHigh) i=terminalHigh := by
      rw [digit_splat _ _ _ (by decide), ite_eq_left hi]
    rw [minimum_digit chosen hi, checkedAdd_get plus i, packedAddresses_get hi, shiftRead, topRead]
    unfold round32 latticeAddress terminalHigh regularCount terminalAddress
    by_cases live : i<1064
    · rw [ite_eq_left live]
      have divide : (32*i+offset+31)/32 = i+(offset+31)/32 := by omega
      rw [divide, Nat.mul_add, min_comm]
    · rw [ite_eq_right live, min_eq_right (by omega), min_eq_left (by omega)]
  · contradiction

def anchorWord (center addresses : ℕ) : Option ℕ := do
  if center < 2^80 then wordOffset latticeLength (splat latticeLength center) addresses else none

theorem anchorWord_get {center addresses result i : ℕ} (hi : i<latticeLength)
    (h : anchorWord center addresses = some result) :
    view result i = (center:ℤ)-digit addresses i := by
  unfold anchorWord at h
  split at h
  · rename_i small
    have fit : center<radix := small.trans (by decide)
    rw [wordOffset_get h hi, digit_splat _ _ _ fit, ite_eq_left hi]
  · contradiction

def lowerTargetWord (a aMinusCap : ℕ) : Option ℕ := do
  let half ← wordCeil latticeLength false a
  let chosen ← wordMax latticeLength aMinusCap half
  wordMax latticeLength (biasWord latticeLength) chosen

theorem bias_view {i : ℕ} (hi : i<latticeLength) : view (biasWord latticeLength) i=0 := by
  rw [view, bias_get hi, sub_self]

theorem lowerTargetWord_get {a aMinusCap result i : ℕ} {cap : ℤ} (hi : i<latticeLength)
    (same : view aMinusCap i = view a i-cap) (h : lowerTargetWord a aMinusCap = some result) :
    view result i = lowerWord (view a i) cap := by
  simp only [lowerTargetWord, bind, Option.bind_eq_some_iff] at h
  obtain ⟨half, read, mid, picked, final⟩ := h
  rw [wordMax_get final hi, wordMax_get picked hi, wordCeil_get read hi, same, bias_view hi]
  rfl

def quadraticTargetWord (a aMinusCap cap : ℕ) : Option ℕ := do
  let cache := make latticeLength
  let twoA ← cache.signedAdd a a
  let triple ← wordConstant latticeLength (3*cap)
  let once ← wordConstant latticeLength cap
  let numerator ← wordSub latticeLength twoA triple
  let residual ← wordSub latticeLength aMinusCap once
  let first ← wordCeil latticeLength true aMinusCap
  let second ← wordCeil latticeLength true numerator
  let two ← wordMax latticeLength second residual
  let three ← wordMax latticeLength first two
  wordMax latticeLength (biasWord latticeLength) three

theorem quadraticTargetWord_get {a aMinusCap cap result i : ℕ} (hi : i<latticeLength)
    (same : view aMinusCap i = view a i-(cap:ℤ)) (h : quadraticTargetWord a aMinusCap cap = some result) :
    view result i = affineWord (view a i) cap := by
  simp only [quadraticTargetWord, bind, Option.bind_eq_some_iff] at h
  obtain ⟨two, htwo, triple, htriple, once, honce, numerator, hnum, residual, hres,
    first, hf, second, hs, pair, hp, combined, hc, final⟩ := h
  rw [wordMax_get final hi, wordMax_get hc hi, wordMax_get hp hi, wordCeil_get hf hi,
    wordCeil_get hs hi, wordSub_get hnum hi, wordSub_get hres hi, signedAdd_view htwo hi,
    wordConstant_get htriple hi, wordConstant_get honce hi, same, bias_view hi]
  unfold affineWord
  have twice : view a i+view a i = 2*view a i := by omega
  have capDiff : view a i-(cap:ℤ)-(cap:ℤ) = view a i-2*(cap:ℤ) := by omega
  rw [twice, capDiff, Nat.cast_mul, Nat.cast_ofNat]
  rfl

def activeWord (offset word : ℕ) : ℕ :=
  blend (livePrefix offset) word (biasWord latticeLength)

theorem activeWord_get {offset word i : ℕ} (hi : i<latticeLength) (positive : 0<offset) :
    view (activeWord offset word) i =
      if latticeAddress i+offset≤terminalHigh then view word i else 0 := by
  rw [activeWord, blend_view, bias_view hi]
  by_cases visible : i<livePrefix offset
  · rw [ite_eq_left visible, ite_eq_left ((livePrefix_exact positive).mp visible)]
  · rw [ite_eq_right visible, ite_eq_right (mt (livePrefix_exact positive).mpr visible)]

/-- The eight residuals use closed packed arithmetic for every lattice
address. The first and second child limits are contiguous prefixes. -/
def affineResidualWords (center prev cap score : ℕ) : Option (Controls ℕ) := do
  let a ← anchorWord center packedAddresses
  let previous ← wordConstant latticeLength prev
  let capWord ← wordConstant latticeLength cap
  let aMinusCap ← wordSub latticeLength a capWord
  let negA ← wordNeg latticeLength a
  let firstAddr ← roundedWord score
  let secondAddr ← roundedWord (2*score)
  let firstAnchor ← anchorWord center firstAddr
  let secondAnchor ← anchorWord center secondAddr
  let low ← lowerTargetWord a aMinusCap
  let high ← quadraticTargetWord a aMinusCap cap
  let linearDrift ← wordSub latticeLength low firstAnchor
  let linearFallback ← wordSub latticeLength low previous
  let subtractDrift ← wordSub latticeLength firstAnchor aMinusCap
  let subtractFallback ← wordNeg latticeLength aMinusCap
  let quadraticDrift ← wordSub latticeLength high secondAnchor
  let quadraticFallback ← wordSub latticeLength high previous
  return ⟨aMinusCap, negA,
    activeWord score linearDrift, activeWord score linearFallback,
    activeWord score subtractDrift, activeWord score subtractFallback,
    activeWord (2*score) quadraticDrift, activeWord (2*score) quadraticFallback⟩

def controlValues (words : Controls ℕ) (i : ℕ) : Controls ℤ :=
  ⟨view words.nextUp i, view words.nextNeg i,
    view words.linearDrift i, view words.linearFallback i,
    view words.subtractDrift i, view words.subtractFallback i,
    view words.quadraticDrift i, view words.quadraticFallback i⟩

theorem affineResidualWords_get {center prev cap score i : ℕ} {words : Controls ℕ}
    (hi : i<latticeLength) (positive : 0<score)
    (h : affineResidualWords center prev cap score = some words) :
    controlValues words i = stageResiduals center prev cap score i := by
  unfold affineResidualWords at h
  obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨previous, hprev, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨capWord, hcap, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨aMinusCap, hminus, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨negA, hnegA, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨firstAddr, hfirst, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨secondAddr, hsecond, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨firstAnchor, hfirstA, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨secondAnchor, hsecondA, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨low, hlow, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨high, hhigh, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨linearDrift, hld, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨linearFallback, hlf, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨subtractDrift, hsd, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨subtractFallback, hsf, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨quadraticDrift, hqd, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨quadraticFallback, hqf, h⟩ := Option.bind_eq_some_iff.mp h
  cases Option.some.inj h
  have aValue : view a i = anchor center (latticeAddress i) := by
    rw [anchorWord_get hi ha, packedAddresses_get hi]; rfl
  have aMinus : view aMinusCap i = view a i-(cap:ℤ) := by
    rw [wordSub_get hminus hi, wordConstant_get hcap hi]
  have firstValue : view firstAnchor i = anchor center (round32 (latticeAddress i+score)) := by
    rw [anchorWord_get hi hfirstA, roundedWord_get hi hfirst]; rfl
  have secondValue : view secondAnchor i = anchor center (round32 (latticeAddress i+2*score)) := by
    rw [anchorWord_get hi hsecondA, roundedWord_get hi hsecond]; rfl
  have lowValue := lowerTargetWord_get hi aMinus hlow
  have highValue := quadraticTargetWord_get hi aMinus hhigh
  have twoPositive : 0<2*score := by omega
  simp only [controlValues, stageResiduals, activeWord_get hi positive, activeWord_get hi twoPositive,
    wordSub_get hld hi, wordSub_get hlf hi, wordSub_get hsd hi, wordNeg_get hsf hi,
    wordSub_get hqd hi, wordSub_get hqf hi, wordNeg_get hnegA hi, wordConstant_get hprev hi,
    lowValue, highValue, aMinus, aValue, firstValue, secondValue]
  have opposite : anchor center (round32 (latticeAddress i+score))-(anchor center (latticeAddress i)-(cap:ℤ)) =
      -(anchor center (latticeAddress i)-cap-anchor center (round32 (latticeAddress i+score))) := by omega
  rw [opposite]

def checkBiased (count word : ℕ) (masks : Coefficients) : Bool :=
  masksValid count masks.pos && masksValid count masks.neg &&
    match (make count).parts word with
    | none => false
    | some signs => planeProduct (splat count 1) masks.pos == signs.1 &&
                    planeProduct (splat count 1) masks.neg == signs.2

theorem checkBiased_at {count word i : ℕ} {masks : Coefficients} (hi : i<count)
    (checked : checkBiased count word masks = true) : PlaneAt masks i (view word i) := by
  simp only [checkBiased, masksValid, Bool.and_eq_true, decide_eq_true_eq] at checked
  obtain ⟨⟨⟨numPos, posFit⟩, ⟨numNeg, negFit⟩⟩, words⟩ := checked
  cases split : (make count).parts word with
  | none => simp [split] at words
  | some signs =>
    simp only [split, Bool.and_eq_true, beq_iff_eq] at words
    rw [parts_eq, LegendreP2.Joint.Packed.leanParts_eq] at split
    have read := LegendreP2.Joint.Packed.parts_get split hi
    have ones : SimdWords.fits count 80 (splat count 1) = true :=
      splat_fits _ _ _ (by decide) (by decide)
    have unit : digit (splat count 1) i = 1 := by simp [digit_splat _ _ _ (by decide : 1 < radix), hi]
    have p := planeProduct_get (i:=i) ones numPos (fun a ha => List.all_eq_true.mp posFit a ha)
    have n := planeProduct_get (i:=i) ones numNeg (fun a ha => List.all_eq_true.mp negFit a ha)
    rw [unit, one_mul, words.1] at p
    rw [unit, one_mul, words.2] at n
    exact ⟨p.symm.trans read.1, n.symm.trans read.2⟩

def checkAffine (center prev cap score : ℕ) (masks : Controls Coefficients) : Bool :=
  match affineResidualWords center prev cap score with
  | none => false
  | some w =>
    checkBiased latticeLength w.nextUp masks.nextUp &&
    checkBiased latticeLength w.nextNeg masks.nextNeg &&
    checkBiased latticeLength w.linearDrift masks.linearDrift &&
    checkBiased latticeLength w.linearFallback masks.linearFallback &&
    checkBiased latticeLength w.subtractDrift masks.subtractDrift &&
    checkBiased latticeLength w.subtractFallback masks.subtractFallback &&
    checkBiased latticeLength w.quadraticDrift masks.quadraticDrift &&
    checkBiased latticeLength w.quadraticFallback masks.quadraticFallback

theorem checkAffine_at {center prev cap score i : ℕ} {masks : Controls Coefficients}
    (hi : i<latticeLength) (scorePositive : 0<score)
    (checked : checkAffine center prev cap score masks = true) :
    ControlsAt masks i (stageResiduals center prev cap score i) := by
  unfold checkAffine at checked
  cases computed : affineResidualWords center prev cap score with
  | none => simp [computed] at checked
  | some words =>
    simp only [computed, Bool.and_eq_true, and_assoc] at checked
    obtain ⟨a,b,c,d,e,f,g,h⟩ := checked
    rw [←affineResidualWords_get hi scorePositive computed]
    exact ⟨checkBiased_at hi a, checkBiased_at hi b, checkBiased_at hi c, checkBiased_at hi d,
      checkBiased_at hi e, checkBiased_at hi f, checkBiased_at hi g, checkBiased_at hi h⟩

theorem validCoefficients_of_affine {center prev cap : ℕ} {control : StepInput} {g : Group}
    (scorePositive : 0<g.score)
    (checked : checkAffine center prev cap g.score (controlMasks control) = true) :
    ∀ i<latticeLength, ValidCoefficients control i center prev cap g := by
  intro i hi
  exact (checkAffine_at hi scorePositive checked).validCoefficients

#print axioms validCoefficients_of_affine

end OppermannP2.CoupledLattice.Packed
