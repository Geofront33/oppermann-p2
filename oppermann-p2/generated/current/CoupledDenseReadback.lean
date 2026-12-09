import CoupledLatticeGeometry

namespace OppermannP2.CoupledLattice.Packed

open LegendreP2 FiniteSieve SimdWords
open Joint.Packed (view)
open HalfTerminalQuadratic CoupledSingleton

def denseTable (hard : Words) : Table :=
  ⟨fun s => digit hard.up s, fun s => -(digit hard.neg s:ℤ)⟩

def frameOf (hard mark : Words) (tel : ℕ) : Frame :=
  ⟨denseTable hard,
    ⟨fun s => view mark.up (roundedIndex s), fun s => view mark.neg (roundedIndex s)⟩,
    fun s => digit tel s⟩

def actualInput (g : Group) (tel nextTel : ℕ) (hard nextHard : Words) (control : StepInput) : StepInput :=
  attachDense g.score tel nextTel hard nextHard
    {control with
      firstMove := childMove g.score
      secondMove := childMove (2*g.score)
      firstLive := if 1≤g.size then livePrefix g.score else 0
      secondLive := if 2≤g.size then livePrefix (2*g.score) else 0
      firstLow := g.low 1
      firstHigh := g.high 1
      secondLow := g.low 2
      secondHigh := g.high 2}

def CoefficientAt (i : ℕ) (coeff : Coefficients) (r : ℤ) : Prop :=
  planeCoeff coeff.pos i = r.toNat ∧ planeCoeff coeff.neg i = (-r).toNat

private theorem linear_projection {i offset : ℕ} {hard : Words} {coeff : Coefficients} {r : ℤ}
    (hi : i<latticeLength) (valid : CoefficientAt i coeff r) :
    LinearAt latticeLength i (projectHard offset hard) coeff
      ((denseTable hard).pos (latticeAddress i+offset))
      ((denseTable hard).neg (latticeAddress i+offset)) r := by
  obtain ⟨up, neg⟩ := projectHard_get (offset:=offset) (dense:=hard) hi
  apply linearAt_of_digits hi _ _ valid.1 valid.2
  · simp only [denseTable, up, Nat.add_comm offset]
  · simp only [denseTable, neg, Nat.add_comm offset]

private theorem tel_projection {i offset tel : ℕ} (hi : i<latticeLength) :
    digit (project32 offset tel) i = digit tel (latticeAddress i+offset) := by
  rw [project32_digit hi, Nat.add_comm offset]

structure ValidCoefficients (control : StepInput) (i : ℕ) (center prev cap : ℤ) (g : Group) : Prop where
  upper : CoefficientAt i control.nextUp (anchor center (latticeAddress i)-cap)
  negative : CoefficientAt i control.nextNeg (-anchor center (latticeAddress i))
  first : latticeAddress i+g.score≤terminalHigh →
    let s := latticeAddress i
    let t := lowerWord (anchor center s) cap
    CoefficientAt i control.linear.drift (t-anchor center (round32 (s+g.score))) ∧
      CoefficientAt i control.linear.fallback (t-prev)
  subtract : latticeAddress i+2*g.score≤terminalHigh →
    let s := latticeAddress i
    let t := anchor center s-cap
    CoefficientAt i control.subtract.drift (-(t-anchor center (round32 (s+g.score)))) ∧
      CoefficientAt i control.subtract.fallback (-t)
  second : latticeAddress i+2*g.score≤terminalHigh →
    let s := latticeAddress i
    let t := affineWord (anchor center s) cap
    CoefficientAt i control.quadratic.drift (t-anchor center (round32 (s+2*g.score))) ∧
      CoefficientAt i control.quadratic.fallback (t-prev)

private theorem dense_quote_up {i offset tel word : ℕ} {hard mark : Words}
    {center prev target : ℤ} {drift fallback : Coefficients} (hi : i<latticeLength)
    (positive : 0<offset) (live : latticeAddress i+offset≤terminalHigh)
    (driftValue : CoefficientAt i drift (target-anchor center (round32 (latticeAddress i+offset))))
    (fallbackValue : CoefficientAt i fallback (target-prev))
    (checked : quoteUp (Simd.Cache.make latticeLength) (shiftMark latticeLength (childMove offset) mark.up)
      ⟨projectHard offset hard, drift, fallback, project32 offset tel⟩ = some word) :
    view word i = (frameOf hard mark tel).read round32 center prev true (latticeAddress i+offset) target := by
  apply quoteUp_read (f:=frameOf hard mark tel) (s:=latticeAddress i+offset) (center:=center) (prev:=prev)
    (target:=target) hi checked
  · change _ = view mark.up (roundedIndex (round32 (latticeAddress i+offset)))
    rw [roundedIndex_round]
    exact child_mark positive live
  · change (digit (project32 offset tel) i:ℤ) = (digit tel (latticeAddress i+offset):ℤ)
    rw [tel_projection hi]
  · exact @linear_projection i offset hard drift _ hi driftValue
  · exact @linear_projection i offset hard fallback _ hi fallbackValue

private theorem dense_quote_neg {i offset tel word : ℕ} {hard mark : Words}
    {center prev target : ℤ} {drift fallback : Coefficients} (hi : i<latticeLength)
    (positive : 0<offset) (live : latticeAddress i+offset≤terminalHigh)
    (driftValue : CoefficientAt i drift (-(target-anchor center (round32 (latticeAddress i+offset)))))
    (fallbackValue : CoefficientAt i fallback (-target))
    (checked : quoteNeg (Simd.Cache.make latticeLength) (shiftMark latticeLength (childMove offset) mark.neg)
      ⟨projectHard offset hard, drift, fallback, 0⟩ = some word) :
    view word i = (frameOf hard mark tel).read round32 center prev false (latticeAddress i+offset) target := by
  apply quoteNeg_read (f:=frameOf hard mark tel) (s:=latticeAddress i+offset) (center:=center) (prev:=prev)
    (target:=target) hi checked
  · change _ = view mark.neg (roundedIndex (round32 (latticeAddress i+offset)))
    rw [roundedIndex_round]
    exact child_mark positive live
  · exact @linear_projection i offset hard drift _ hi driftValue
  · exact @linear_projection i offset hard fallback _ hi fallbackValue

/-- An actual dense state supplies every hard and carry read. The five
coefficient functions specify the remaining lattice data. -/
theorem readback_of_dense {i tel nextTel : ℕ} {g : Group}
    {center prev cap : ℤ} {hard nextHard mark : Words} {control : StepInput}
    (hi : i<latticeLength) (score : 0<g.score) (coefficients : ValidCoefficients control i center prev cap g)
    (ordinary : ((denseTable nextHard).pos (latticeAddress i) =
        (FiniteSieve.step Grid.Q terminalHigh g (denseTable hard)).pos (latticeAddress i)) ∧
      ((denseTable nextHard).neg (latticeAddress i) =
        (FiniteSieve.step Grid.Q terminalHigh g (denseTable hard)).neg (latticeAddress i)))
    (carry : (digit nextTel (latticeAddress i):ℤ) =
      (digit tel (latticeAddress i):ℤ)+(cap-prev)*(digit hard.up (latticeAddress i):ℤ)) :
    LaneReadback latticeLength i (latticeAddress i) center prev cap g (frameOf hard mark tel)
      (actualInput g tel nextTel hard nextHard control) mark := by
  have firstLive : (i < (actualInput g tel nextTel hard nextHard control).firstLive) ↔
      1≤g.size ∧ latticeAddress i+g.score≤terminalHigh := by
    change (i < (if 1≤g.size then livePrefix g.score else 0)) ↔ _
    by_cases valid : 1≤g.size <;> simp [valid, livePrefix_exact score]
  have twoScore : 0<2*g.score := by omega
  have secondLive : (i < (actualInput g tel nextTel hard nextHard control).secondLive) ↔
      2≤g.size ∧ latticeAddress i+2*g.score≤terminalHigh := by
    change (i < (if 2≤g.size then livePrefix (2*g.score) else 0)) ↔ _
    by_cases valid : 2≤g.size <;> simp [valid, livePrefix_exact twoScore]
  refine ⟨firstLive, secondLive, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [frameOf, rootIndex hi]
  · simp only [frameOf, rootIndex hi]
  · change (digit (project32 0 nextTel) i:ℤ) = _
    rw [tel_projection hi, Nat.add_zero]
    exact carry
  · have proof := linear_projection (hard:=nextHard) (offset:=0) hi coefficients.upper
    rw [Nat.add_zero, ordinary.1, ordinary.2] at proof
    exact proof
  · have proof := linear_projection (hard:=nextHard) (offset:=0) hi coefficients.negative
    rw [Nat.add_zero, ordinary.1, ordinary.2] at proof
    exact proof
  · intro visible word checked
    have physical := (firstLive.mp visible).2
    obtain ⟨drift, fallback⟩ := coefficients.first physical
    exact dense_quote_up (center:=center) (prev:=prev) (target:=lowerWord (anchor center (latticeAddress i)) cap)
      hi score physical drift fallback checked
  · intro visible word checked
    have physical := (secondLive.mp visible).2
    have one : latticeAddress i+g.score≤terminalHigh := by omega
    obtain ⟨drift, fallback⟩ := coefficients.subtract physical
    exact dense_quote_neg (center:=center) (prev:=prev) (target:=anchor center (latticeAddress i)-cap)
      hi score one drift fallback checked
  · intro visible word checked
    have physical := (secondLive.mp visible).2
    obtain ⟨drift, fallback⟩ := coefficients.second physical
    exact dense_quote_up (center:=center) (prev:=prev) (target:=affineWord (anchor center (latticeAddress i)) cap)
      hi twoScore physical drift fallback checked

#print axioms readback_of_dense

open CoupledSingleton.Route (Refines)

theorem dense_step_refines {tel nextTel : ℕ} {g : Group} {center prev cap : ℤ}
    {hard nextHard mark after : Words} {control : StepInput}
    (score : 0<g.score)
    (coefficients : ∀ i<latticeLength, ValidCoefficients control i center prev cap g)
    (ordinary : ∀ s ≤ terminalHigh,
      (denseTable nextHard).pos s = (FiniteSieve.step Grid.Q terminalHigh g (denseTable hard)).pos s ∧
      (denseTable nextHard).neg s = (FiniteSieve.step Grid.Q terminalHigh g (denseTable hard)).neg s)
    (carry : ∀ s, (digit nextTel s:ℤ) = (digit tel s:ℤ)+(cap-prev)*(digit hard.up s:ℤ))
    (checked : step latticeLength (Simd.Cache.make latticeLength)
      (actualInput g tel nextTel hard nextHard control) mark = some after) :
    Refines ((frameOf hard mark tel).advance round32 Grid.Q center prev cap g)
      (frameOf nextHard after nextTel) := by
  refine refines_stage _ rfl checked ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ ?_ ?_ ?_
  · intro s live
    obtain ⟨up, neg⟩ := ordinary s live
    exact ⟨up.ge, neg.ge⟩
  · intro s _
    exact (carry s).ge
  · intro s live kept
    obtain ⟨i, inside, rfl⟩ := lane_of_address kept live
    refine ⟨i, inside, readback_of_dense inside score (coefficients i inside)
      (ordinary _ (lattice_live i)) (carry _), ?_, ?_⟩ <;> simp only [frameOf, rootIndex inside, le_refl]

#print axioms dense_step_refines

theorem seed_frame_refines {hard marks : Words} {up neg : Coefficients} {center : ℤ}
    (upper : linear (Simd.Cache.make latticeLength) (projectHard 0 hard) up = some marks.up)
    (lower : linear (Simd.Cache.make latticeLength) (projectHard 0 hard) neg = some marks.neg)
    (coefficients : ∀ i<latticeLength,
      CoefficientAt i up (anchor center (latticeAddress i)) ∧
      CoefficientAt i neg (-anchor center (latticeAddress i))) :
    Refines (Frame.seed (denseTable hard) center) (frameOf hard marks 0) := by
  refine ⟨fun _ _ => ⟨le_rfl,le_rfl⟩, ?_, ?_⟩
  · intro s _
    simp [Frame.seed, frameOf, digit]
  · intro s live kept sign
    obtain ⟨i, hi, rfl⟩ := lane_of_address kept live
    obtain ⟨pos, neg⟩ := coefficients i hi
    have upEq := @linear_projection i 0 hard _ _ hi pos marks.up upper
    have negEq := @linear_projection i 0 hard _ _ hi neg marks.neg lower
    rw [Nat.add_zero] at upEq negEq
    cases sign
    · simp only [Frame.seed, frameOf, Table.atSign, Bool.false_eq_true, ite_false, rootIndex hi]
      exact negEq.ge
    · simp only [Frame.seed, frameOf, Table.atSign, ite_true, rootIndex hi]
      exact upEq.ge

#print axioms seed_frame_refines

end OppermannP2.CoupledLattice.Packed
