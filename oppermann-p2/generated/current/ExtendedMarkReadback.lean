import ExtendedProjection
import ExtendedResidual
import MonotonePacked
import RebasedReplay

/-! Relate a packed update and its monotone retention to the rebased marked sieve. -/

namespace OppermannP2.CoupledLattice.Packed.Extended

open LegendreP2 FiniteSieve SimdWords Simd.Cache
open Joint.Packed (view)
open CoupledSingleton (Frame anchor lowerWord affineWord)
open HalfTerminalQuadratic
open private ceil_twice from CoupledPackedBridge

private theorem price_one (g : Group) (initial first second : ℤ) :
    price Grid.Q 1 g initial first second = initial + addterm Grid.Q g first 1 + addterm Grid.Q g second 2 := by
  simp only [price, Nat.one_add, Nat.one_mul, ceil_twice]

private theorem stored_root {reference s : ℕ} (fixed : Rebased.round32 reference s = s)
    (f : Frame) (center prev : ℤ) (sign : Bool) :
    f.read (Rebased.round32 reference) center prev sign s (anchor center s) ≤ f.mark.atSign sign s := by
  unfold Frame.read
  rw [fixed, sub_self]
  cases sign <;> simp [Joint.linear]

/-- Each live lane ties the packed operands to one address of the scalar update. -/
structure LaneReadback (reference rankCap length i s : ℕ) (center prev cap : ℤ) (g : Group)
    (f : Frame) (input : StepInput) (prior : Words) : Prop where
  first : (i < input.firstLive) ↔ 1≤g.size ∧ s+g.score≤reference+511
  second : (i < input.secondLive) ↔ 2≤g.size ∧ s+2*g.score≤reference+511
  oldUp : view prior.up i = f.mark.pos s
  oldNeg : view prior.neg i = f.mark.neg s
  nextTel : (digit input.nextTel i:ℤ) = f.atCap s+(cap-prev)*f.hard.pos s
  up : LinearAt length i input.nextHard input.nextUp
    ((Rebased.cappedStep Grid.Q reference rankCap g f.hard).pos s)
    ((Rebased.cappedStep Grid.Q reference rankCap g f.hard).neg s) (anchor center s-cap)
  neg : LinearAt length i input.nextHard input.nextNeg
    ((Rebased.cappedStep Grid.Q reference rankCap g f.hard).pos s)
    ((Rebased.cappedStep Grid.Q reference rankCap g f.hard).neg s) (-anchor center s)
  firstRead : i < input.firstLive → ∀ word,
    quoteUp (make length) (shiftMark length input.firstMove prior.up) input.linear = some word →
    view word i = f.read (Rebased.round32 reference) center prev true (s+g.score) (lowerWord (anchor center s) cap)
  subtractRead : i < input.secondLive → ∀ word,
    quoteNeg (make length) (shiftMark length input.firstMove prior.neg) input.subtract = some word →
    view word i = f.read (Rebased.round32 reference) center prev false (s+g.score) (anchor center s-cap)
  secondRead : i < input.secondLive → ∀ word,
    quoteUp (make length) (shiftMark length input.secondMove prior.up) input.quadratic = some word →
    view word i = f.read (Rebased.round32 reference) center prev true (s+2*g.score) (affineWord (anchor center s) cap)

theorem stage_lane_bounds {reference rankCap length i s cutoff : ℕ} {center prev cap : ℤ} {g : Group}
    {f : Frame} {input : StepInput} {prior next after : Words}
    (hi : i<length) (fixed : Rebased.round32 reference s = s)
    (d : LaneReadback reference rankCap length i s center prev cap g f input prior)
    (first : input.firstLow = g.low 1 ∧ input.firstHigh = g.high 1)
    (second : input.secondLow = g.low 2 ∧ input.secondHigh = g.high 2)
    (checked : Packed.step length (make length) input prior = some next)
    (retained : packedRetain length cutoff prior next = some after)
    (included : i < cutoff ↔ cap ≤ anchor center s) :
    let frame := Rebased.advance f Grid.Q reference rankCap center prev cap g
    frame.mark.pos s ≤ view after.up i ∧ frame.mark.neg s ≤ view after.neg i := by
  unfold Packed.step at checked
  split at checked
  · contradiction
  simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at checked
  obtain ⟨ou, hou, fu, hfu, fn, hfn, qp, hqp, tp, htp, lin, hlin, neg, hneg,
    qm, hqm, tm, htm, qs, hqs, ts, hts, join, hjoin, quad, hquad, up, hup, rfl⟩ := checked
  rw [first.1, first.2] at htp htm
  rw [second.1, second.2] at hts
  have fallbackUp := unsigned_add_view (i:=i) hfu
  rw [d.up ou hou, d.nextTel, add_comm] at fallbackUp
  have fallbackNeg := d.neg fn hfn
  have rawUp : Rebased.markedWord Grid.Q reference s center cap g true
      (f.atCap s+(cap-prev)*f.hard.pos s+Joint.linear (anchor center s-cap)
        ((Rebased.cappedStep Grid.Q reference rankCap g f.hard).pos s)
        ((Rebased.cappedStep Grid.Q reference rankCap g f.hard).neg s))
      (f.read (Rebased.round32 reference) center prev) ≤ view (blend input.secondLive up fu) i := by
    rw [blend_view]
    simp only [Rebased.markedWord, ite_true]
    by_cases visible : i < input.secondLive
    · rw [ite_eq_left visible, ite_eq_left (d.second.mp visible), minimum_view hup hi, fallbackUp,
        signedAdd_view hquad hi, signedAdd_view hjoin hi, d.oldUp, scale_view g 1 htm hi,
        scale_view g 2 hts hi, d.subtractRead visible qm hqm, d.secondRead visible qs hqs, price_one]
      exact min_le_min_left _ (add_le_add (add_le_add (stored_root fixed f center prev true) le_rfl) le_rfl)
    · rw [ite_eq_right visible, ite_eq_right (mt d.second.mpr visible), fallbackUp]
  have rawNeg : Rebased.markedWord Grid.Q reference s center cap g false
      (Joint.linear (-anchor center s)
        ((Rebased.cappedStep Grid.Q reference rankCap g f.hard).pos s)
        ((Rebased.cappedStep Grid.Q reference rankCap g f.hard).neg s))
      (f.read (Rebased.round32 reference) center prev) ≤ view (blend input.firstLive neg fn) i := by
    rw [blend_view]
    simp only [Rebased.markedWord, Bool.false_eq_true, ite_false]
    by_cases visible : i < input.firstLive
    · rw [ite_eq_left visible, ite_eq_left (d.first.mp visible), minimum_view hneg hi, fallbackNeg,
        signedAdd_view hlin hi, d.oldNeg, scale_view g 1 htp hi, d.firstRead visible qp hqp]
      exact min_le_min_left _ (add_le_add (stored_root fixed f center prev false) le_rfl)
    · rw [ite_eq_right visible, ite_eq_right (mt d.first.mpr visible), fallbackNeg]
  obtain ⟨upper, lower⟩ := packedRetain_read retained hi
  simp only [Rebased.advance, Frame.retain]
  constructor
  · rw [upper, d.oldUp]
    by_cases keep : cap ≤ anchor center s
    · rw [ite_eq_left keep, ite_eq_left (included.mpr keep)]
      exact min_le_min_left _ rawUp
    · rw [ite_eq_right keep, ite_eq_right (mt included.mp keep)]
      exact rawUp
  · rw [lower]
    exact rawNeg

#print axioms stage_lane_bounds

def frameOf (last : ℕ) (hard mark : Words) (tel : ℕ) : Frame :=
  ⟨denseTable hard,
    ⟨fun s => view mark.up (FiniteFeeChord.latticeIndex last s),
     fun s => view mark.neg (FiniteFeeChord.latticeIndex last s)⟩,
    fun s => digit tel s⟩

def actualInput (last : ℕ) (g : Group) (tel nextTel : ℕ) (hard nextHard : Words)
    (control : StepInput) : StepInput :=
  attachDense last g.score tel nextTel hard nextHard
    {control with
      firstMove := childMove g.score
      secondMove := childMove (2*g.score)
      firstLive := if 1≤g.size then FiniteFeeChord.livePrefix last g.score else 0
      secondLive := if 2≤g.size then FiniteFeeChord.livePrefix last (2*g.score) else 0
      firstLow := g.low 1
      firstHigh := g.high 1
      secondLow := g.low 2
      secondHigh := g.high 2}

/-- The old positive bounds apply through the last address below the cap. -/
def retainPrefix (last : ℕ) (center cap : ℤ) : ℕ :=
  let limit := (center-cap).toNat
  if center < cap then 0
  else if FiniteFeeChord.latticeTop last ≤ limit then FiniteFeeChord.latticeLength last
  else min (last+1) (limit/32+1)

theorem retainPrefix_exact {last i : ℕ} {center cap : ℤ} (hi : i<FiniteFeeChord.latticeLength last) :
    i < retainPrefix last center cap ↔ cap ≤ anchor center (FiniteFeeChord.latticeAddress last i) := by
  unfold retainPrefix FiniteFeeChord.latticeAddress FiniteFeeChord.latticeLength FiniteFeeChord.latticeTop anchor at *
  dsimp only
  by_cases empty : center<cap
  · rw [ite_eq_left empty]
    omega
  · rw [ite_eq_right empty]
    by_cases all : 32*last+31≤(center-cap).toNat
    · rw [ite_eq_left all]
      split <;> omega
    · rw [ite_eq_right all]
      by_cases regular : i≤last
      · rw [ite_eq_left regular, Nat.lt_min]
        omega
      · rw [ite_eq_right regular, Nat.lt_min]
        omega

def stoppedStep (last : ℕ) (center cap : ℤ) (input : StepInput) (prior : Words) : Option Words := do
  let length := FiniteFeeChord.latticeLength last
  let next ← Packed.step length (make length) input prior
  packedRetain length (retainPrefix last center cap) prior next

private theorem roundAddress_eq {last reference s : ℕ} (top : FiniteFeeChord.latticeTop last=reference+511) :
    roundAddress last s = Rebased.round32 reference s := by
  unfold roundAddress Rebased.round32
  rw [top]

private theorem rounded_index {last reference s : ℕ} (top : FiniteFeeChord.latticeTop last=reference+511) :
    FiniteFeeChord.latticeIndex last (Rebased.round32 reference s)=FiniteFeeChord.latticeIndex last s := by
  rw [←roundAddress_eq top]
  change FiniteFeeChord.latticeIndex last (min (FiniteFeeChord.latticeTop last) (FiniteFeeChord.nextLattice s)) = _
  rw [←FiniteFeeChord.latticeAddress_index]
  exact FiniteFeeChord.latticeIndex_address (FiniteFeeChord.latticeIndex_lt last s)

private theorem child_word_view {last i offset mark : ℕ} (positive : 0<offset)
    (live : FiniteFeeChord.latticeAddress last i+offset≤FiniteFeeChord.latticeTop last) :
    view (shiftMark (FiniteFeeChord.latticeLength last) (childMove offset) mark) i =
      view mark (FiniteFeeChord.latticeIndex last (FiniteFeeChord.latticeAddress last i+offset)) := by
  have h := FiniteFeeChord.latticeIndex_child positive live
  have inside := FiniteFeeChord.latticeIndex_lt last (FiniteFeeChord.latticeAddress last i+offset)
  rw [h] at inside ⊢
  exact shiftMark_view (by unfold childMove; omega)

private theorem linear_projection {last i offset : ℕ} {hard : Words} {coeff : Coefficients} {r : ℤ}
    (capacity : last+1≤2^11) (hi : i<FiniteFeeChord.latticeLength last) (valid : CoefficientAt i coeff r) :
    LinearAt (FiniteFeeChord.latticeLength last) i (projectHard last offset hard) coeff
      ((denseTable hard).pos (FiniteFeeChord.latticeAddress last i+offset))
      ((denseTable hard).neg (FiniteFeeChord.latticeAddress last i+offset)) r := by
  obtain ⟨up, neg⟩ := projectHard_get (offset:=offset) (dense:=hard) capacity hi
  apply linearAt_of_digits hi _ _ valid.1 valid.2
  · simp only [denseTable, up, Nat.add_comm offset]
  · simp only [denseTable, neg, Nat.add_comm offset]

private theorem quoteUp_of_projection {last reference i offset tel word : ℕ} {hard mark : Words}
    {center prev target : ℤ} {drift fallback : Coefficients}
    (capacity : last+1≤2^11) (hi : i<FiniteFeeChord.latticeLength last)
    (top : FiniteFeeChord.latticeTop last=reference+511) (positive : 0<offset)
    (live : FiniteFeeChord.latticeAddress last i+offset≤FiniteFeeChord.latticeTop last)
    (driftValue : CoefficientAt i drift (target-anchor center (roundAddress last (FiniteFeeChord.latticeAddress last i+offset))))
    (fallbackValue : CoefficientAt i fallback (target-prev))
    (checked : quoteUp (make (FiniteFeeChord.latticeLength last))
      (shiftMark (FiniteFeeChord.latticeLength last) (childMove offset) mark.up)
      ⟨projectHard last offset hard, drift, fallback, project32 last offset tel⟩ = some word) :
    view word i = (frameOf last hard mark tel).read (Rebased.round32 reference) center prev true
      (FiniteFeeChord.latticeAddress last i+offset) target := by
  simp only [quoteUp, bind, Option.bind_eq_some_iff] at checked
  obtain ⟨a, ha, b, hb, c, hc, d, hd, chosen⟩ := checked
  have driftRead := linear_projection (hard:=hard) (offset:=offset) capacity hi driftValue a ha
  have fallbackRead := linear_projection (hard:=hard) (offset:=offset) capacity hi fallbackValue c hc
  rw [minimum_view chosen hi, signedAdd_view hb hi, unsigned_add_view hd, driftRead, fallbackRead,
    child_word_view positive live, Frame.read, Frame.fallback]
  simp only [frameOf, Table.atSign, ite_true, rounded_index top, project32_digit capacity hi, roundAddress_eq top,
    Nat.add_comm offset, add_comm (Joint.linear _ _ _)]

private theorem quoteNeg_of_projection {last reference i offset tel word : ℕ} {hard mark : Words}
    {center prev target : ℤ} {drift fallback : Coefficients}
    (capacity : last+1≤2^11) (hi : i<FiniteFeeChord.latticeLength last)
    (top : FiniteFeeChord.latticeTop last=reference+511) (positive : 0<offset)
    (live : FiniteFeeChord.latticeAddress last i+offset≤FiniteFeeChord.latticeTop last)
    (driftValue : CoefficientAt i drift (-(target-anchor center (roundAddress last (FiniteFeeChord.latticeAddress last i+offset)))))
    (fallbackValue : CoefficientAt i fallback (-target))
    (checked : quoteNeg (make (FiniteFeeChord.latticeLength last))
      (shiftMark (FiniteFeeChord.latticeLength last) (childMove offset) mark.neg)
      ⟨projectHard last offset hard, drift, fallback, 0⟩ = some word) :
    view word i = (frameOf last hard mark tel).read (Rebased.round32 reference) center prev false
      (FiniteFeeChord.latticeAddress last i+offset) target := by
  simp only [quoteNeg, bind, Option.bind_eq_some_iff] at checked
  obtain ⟨a, ha, b, hb, c, hc, chosen⟩ := checked
  have driftRead := linear_projection (hard:=hard) (offset:=offset) capacity hi driftValue a ha
  have fallbackRead := linear_projection (hard:=hard) (offset:=offset) capacity hi fallbackValue c hc
  rw [minimum_view chosen hi, signedAdd_view hb hi, driftRead, fallbackRead,
    child_word_view positive live, Frame.read, Frame.fallback]
  simp only [frameOf, Table.atSign, Bool.false_eq_true, ite_false, rounded_index top, roundAddress_eq top]

theorem readback_of_actual {last reference rankCap i tel nextTel : ℕ} {g : Group}
    {center prev cap : ℤ} {hard nextHard mark : Words} {control : StepInput}
    (capacity : last+1≤2^11) (hi : i<FiniteFeeChord.latticeLength last)
    (top : FiniteFeeChord.latticeTop last=reference+511) (score : 0<g.score)
    (coefficients : ValidCoefficients last control i center prev cap g)
    (ordinary : ∀ s ≤ reference+511,
      (denseTable nextHard).pos s = (Rebased.cappedStep Grid.Q reference rankCap g (denseTable hard)).pos s ∧
      (denseTable nextHard).neg s = (Rebased.cappedStep Grid.Q reference rankCap g (denseTable hard)).neg s)
    (carry : ∀ s, (digit nextTel s:ℤ) = (digit tel s:ℤ)+(cap-prev)*(digit hard.up s:ℤ)) :
    LaneReadback reference rankCap (FiniteFeeChord.latticeLength last) i
      (FiniteFeeChord.latticeAddress last i) center prev cap g (frameOf last hard mark tel)
      (actualInput last g tel nextTel hard nextHard control) mark := by
  have firstLive : (i < (actualInput last g tel nextTel hard nextHard control).firstLive) ↔
      1≤g.size ∧ FiniteFeeChord.latticeAddress last i+g.score≤reference+511 := by
    change (i < (if 1≤g.size then FiniteFeeChord.livePrefix last g.score else 0)) ↔ _
    rw [←top]
    by_cases valid : 1≤g.size <;> simp [valid, FiniteFeeChord.livePrefix_exact score]
  have twoScore : 0<2*g.score := by omega
  have secondLive : (i < (actualInput last g tel nextTel hard nextHard control).secondLive) ↔
      2≤g.size ∧ FiniteFeeChord.latticeAddress last i+2*g.score≤reference+511 := by
    change (i < (if 2≤g.size then FiniteFeeChord.livePrefix last (2*g.score) else 0)) ↔ _
    rw [←top]
    by_cases valid : 2≤g.size <;> simp [valid, FiniteFeeChord.livePrefix_exact twoScore]
  have current := FiniteFeeChord.latticeAddress_live last i
  rw [top] at current
  obtain ⟨up, neg⟩ := ordinary _ current
  refine ⟨firstLive, secondLive, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [frameOf, FiniteFeeChord.latticeIndex_address hi]
  · simp only [frameOf, FiniteFeeChord.latticeIndex_address hi]
  · change (digit (project32 last 0 nextTel) i:ℤ) = _
    rw [project32_digit capacity hi, Nat.zero_add]
    exact carry _
  · have proof := linear_projection (hard:=nextHard) (offset:=0) capacity hi coefficients.upper
    rw [Nat.add_zero, up, neg] at proof
    exact proof
  · have proof := linear_projection (hard:=nextHard) (offset:=0) capacity hi coefficients.negative
    rw [Nat.add_zero, up, neg] at proof
    exact proof
  · intro visible word checked
    have physical := (firstLive.mp visible).2
    rw [←top] at physical
    obtain ⟨drift, fallback⟩ := coefficients.first physical
    exact quoteUp_of_projection capacity hi top score physical drift fallback checked
  · intro visible word checked
    have physical := (secondLive.mp visible).2
    rw [←top] at physical
    have one : FiniteFeeChord.latticeAddress last i+g.score≤FiniteFeeChord.latticeTop last := by omega
    obtain ⟨drift, fallback⟩ := coefficients.subtract physical
    exact quoteNeg_of_projection capacity hi top score one drift fallback checked
  · intro visible word checked
    have physical := (secondLive.mp visible).2
    rw [←top] at physical
    obtain ⟨drift, fallback⟩ := coefficients.second physical
    exact quoteUp_of_projection capacity hi top twoScore physical drift fallback checked

theorem actual_stage_refines {last reference rankCap tel nextTel increase : ℕ} {g : Group}
    {center prev cap : ℤ} {hard nextHard mark after : Words} {control : StepInput}
    (capacity : last+1≤2^11) (top : FiniteFeeChord.latticeTop last=reference+511) (score : 0<g.score)
    (coefficients : ∀ i<FiniteFeeChord.latticeLength last, ValidCoefficients last control i center prev cap g)
    (ordinary : ∀ s ≤ reference+511,
      (denseTable nextHard).pos s = (Rebased.cappedStep Grid.Q reference rankCap g (denseTable hard)).pos s ∧
      (denseTable nextHard).neg s = (Rebased.cappedStep Grid.Q reference rankCap g (denseTable hard)).neg s)
    (gap : (increase:ℤ)=cap-prev)
    (telChecked : capStep (reference+512) (make (reference+512)) tel increase hard.up = some nextTel)
    (markChecked : stoppedStep last center cap (actualInput last g tel nextTel hard nextHard control) mark = some after) :
    Rebased.Refines reference (Rebased.advance (frameOf last hard mark tel) Grid.Q reference rankCap center prev cap g)
      (frameOf last nextHard after nextTel) := by
  have carry (s : ℕ) : (digit nextTel s:ℤ) = (digit tel s:ℤ)+(cap-prev)*(digit hard.up s:ℤ) := by
    rw [capStep_get telChecked (i:=s), Nat.cast_add, Nat.cast_mul, gap, mul_comm]
  refine ⟨?_, ?_, ?_⟩
  · intro s live
    exact ⟨(ordinary s live).1.ge, (ordinary s live).2.ge⟩
  · intro s _
    exact (carry s).ge
  · intro s live kept u
    simp only [stoppedStep, bind, Option.bind_eq_some_iff] at markChecked
    obtain ⟨raw, checked, retained⟩ := markChecked
    have physical : s≤FiniteFeeChord.latticeTop last := top ▸ live
    have present : s%32=0 ∨ s=FiniteFeeChord.latticeTop last := by simpa only [top, Rebased.kept32] using kept
    let i := FiniteFeeChord.latticeIndex last s
    have hi : i<FiniteFeeChord.latticeLength last := FiniteFeeChord.latticeIndex_lt last s
    have address : FiniteFeeChord.latticeAddress last i = s := FiniteFeeChord.lattice_reaches physical present
    have fixed : Rebased.round32 reference (FiniteFeeChord.latticeAddress last i)=FiniteFeeChord.latticeAddress last i := by
      rw [address, ←roundAddress_eq top]
      change min (FiniteFeeChord.latticeTop last) (FiniteFeeChord.nextLattice s) = s
      rwa [←FiniteFeeChord.latticeAddress_index]
    have reads := readback_of_actual (mark:=mark) capacity hi top score (coefficients i hi) ordinary carry
    have result := stage_lane_bounds hi fixed reads ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ checked retained (retainPrefix_exact hi)
    rw [address] at result
    cases u
    · exact result.2
    · exact result.1

#print axioms actual_stage_refines

end OppermannP2.CoupledLattice.Packed.Extended
