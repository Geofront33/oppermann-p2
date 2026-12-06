import OppermannP2.HalfTerminalSharedWheelSplitGeometry
import OppermannP2.HalfTerminalSharedWheelInteger

/-! Check each side using whichever verified enclosure gives the tighter bound. -/

namespace OppermannP2.HalfTerminalSharedWheel.Split

open LegendreP2 Greaves.Wheel
open Period30030 (run startWave)

def compareWord (above : Bool) (word : ℕ) (p : Polynomial) : Polynomial :=
  let claimed : Polynomial := ⟨2002*(word:ℤ),0,0⟩
  let actual := p.scale (2*(Grid.Q:ℤ))
  if above then claimed.sub actual else actual.sub claimed

def checkSide (above : Bool) (word i a b : ℕ) : Bool :=
  let passes := fun p => (compareWord above word p).check a b (knot (i+1))
  passes (farPolynomial above) || passes (splitPolynomial i above) ||
    (decide (knot i<clip) && passes (directPolynomial i above))

def checkBand (i a b lower upper : ℕ) : Bool :=
  (decide (lower=0) || checkSide false lower i a b) && checkSide true upper i a b

noncomputable def encloses (above : Bool) (p : Polynomial) (r c : ℝ) : Prop :=
  if above then 2002*twiceMass 30030 r c ≤ p.eval r else p.eval r ≤ 2002*twiceMass 30030 r c

private theorem word_eval (word : ℕ) (r : ℝ) :
    (Polynomial.mk (2002*(word:ℤ)) 0 0).eval r = 2002*(word:ℝ)*r^2 := by
  simp [Polynomial.eval]

private theorem side_from_polynomial {above : Bool} {word : ℕ} {p : Polynomial} {a c : ℝ}
    (a0 : 0<a) (math : encloses above p (2*a) c) (tested : 0 ≤ (compareWord above word p).eval (2*a)) :
    if above then normalized 30030 a c ≤ word else (word:ℝ) ≤ normalized 30030 a c := by
  cases above <;> simp only [compareWord,Bool.false_eq_true,↓reduceIte,Polynomial.eval_sub,
    Polynomial.eval_scale,word_eval,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast] at tested <;>
    simp only [encloses,Bool.false_eq_true,↓reduceIte,twiceMass,show 2*a/2=a by ring] at math <;>
    simp only [Bool.false_eq_true,↓reduceIte,normalized]
  · rw [le_div_iff₀ (sq_pos_of_pos a0)]
    nlinarith only [tested,mul_le_mul_of_nonneg_left math (by positivity : 0≤2*(Grid.Q:ℝ))]
  · rw [div_le_iff₀ (sq_pos_of_pos a0)]
    nlinarith only [tested,mul_le_mul_of_nonneg_left math (by positivity : 0≤2*(Grid.Q:ℝ))]

private theorem checkSide_sound {result : Wave} (corners : run 0 clip startWave=some result)
    {above : Bool} {word i a b : ℕ} (positive : 0<b) (passed : checkSide above word i a b=true)
    {r c : ℝ} (r0 : 0<r) (inside : (knot i:ℝ) ≤ 2*r) (bound : (a:ℝ)/b ≤ 2*r)
    (stop : 2*r < (knot (i+1):ℝ)) :
    if above then normalized 30030 r c ≤ word else (word:ℝ) ≤ normalized 30030 r c := by
  have nonneg : (0:ℝ) ≤ 2*r := by positivity
  have packed {p : Polynomial} (test : (compareWord above word p).check a b (knot (i+1))=true)
      (math : encloses above p (2*r) c) :=
    side_from_polynomial r0 math (Polynomial.check_sound positive test bound stop.le)
  simp only [checkSide,Bool.or_eq_true,Bool.and_eq_true] at passed
  rcases passed with (tail|merged)|⟨visible,details⟩
  · apply packed tail
    have bounds := far_polynomial_bounds (c:=c) nonneg
    cases above
    · exact bounds.1
    · exact bounds.2
  · apply packed merged
    have bounds := split_bounds (c:=c) nonneg inside stop
    cases above
    · exact bounds.1
    · exact bounds.2
  apply packed details
  have bounds := direct_bounds corners (of_decide_eq_true visible) (c:=c) nonneg inside stop
  cases above
  · exact bounds.1
  · exact bounds.2

theorem checkBand_sound {result : Wave} (corners : run 0 clip startWave=some result)
    {i a b lo hi : ℕ} (positive : 0<b) (passed : checkBand i a b lo hi=true)
    {r c : ℝ} (r0 : 0<r) (inside : (knot i:ℝ) ≤ 2*r) (bound : (a:ℝ)/b ≤ 2*r)
    (stop : 2*r < (knot (i+1):ℝ)) :
    (lo:ℝ) ≤ normalized 30030 r c ∧ normalized 30030 r c ≤ hi := by
  simp only [checkBand,Bool.and_eq_true,Bool.or_eq_true] at passed
  constructor
  · rcases passed.1 with zero|proof
    · have eq : lo=0 := of_decide_eq_true zero
      rw [eq,Nat.cast_zero]
      unfold normalized Greaves.Wheel.mass latticeTent
      positivity
    exact checkSide_sound corners positive proof r0 inside bound stop
  exact checkSide_sound corners positive passed.2 r0 inside bound stop

#print axioms checkBand_sound

end OppermannP2.HalfTerminalSharedWheel.Split
