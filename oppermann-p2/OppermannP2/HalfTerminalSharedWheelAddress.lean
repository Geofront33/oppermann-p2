import OppermannP2.HalfTerminalSharedWheelSeed

/-! A finite radius scan plus one analytic tail certifies every exact address
needed by the shared physical hard sieve. -/

namespace OppermannP2.HalfTerminalSharedWheel

open LegendreP2 FiniteSieve Greaves.Wheel

noncomputable section

def lineSlope (word : ℕ → ℕ) (j : ℕ) : ℤ :=
  2*(Grid.Q:ℤ)*((word (j+1):ℤ)-word j)

def lineIntercept (word : ℕ → ℕ) (j : ℕ) : ℤ :=
  2*(Grid.Q:ℤ)*word j-j*lineSlope word j

structure CellCertificate (low high : ℕ → ℕ) (j : ℕ) (start : ℝ) (lower upper : ℕ) : Prop where
  positive : 0 < upper
  lowStart : (lower:ℝ)*start^2 ≤ (lineSlope low j:ℝ)*start+lineIntercept low j
  lowEnd : (lower:ℝ)*(j+1)^2 ≤ (lineSlope low j:ℝ)*(j+1)+lineIntercept low j
  highMin :
    let x := max start (min ((j:ℝ)+1) ((lineSlope high j:ℝ)/(2*upper)))
    (lineSlope high j:ℝ)*x+lineIntercept high j ≤ (upper:ℝ)*x^2

structure TailCertificate (r density C : ℝ) (lower upper : ℕ) : Prop where
  positive : 0 < r
  below : lower=0 ∨ (lower:ℝ) ≤ (Grid.Q:ℝ)*(density-4*C/r^2)
  above : (Grid.Q:ℝ)*(density+4*C/r^2) ≤ (upper:ℝ)

def normalized (W : ℕ) (a c : ℝ) : ℝ :=
  (Grid.Q:ℝ)*mass W (classes W) a c/a^2

private theorem linear_eq (word : ℕ → ℕ) (j : ℕ) (x : ℝ) :
    (lineSlope word j:ℝ)*x+lineIntercept word j =
      2*(Grid.Q:ℝ)*((1-(x-j))*(word j:ℝ)+(x-j)*word (j+1)) := by
  unfold lineIntercept lineSlope
  push_cast
  ring

/-- A certificate for a single (possibly partially clipped) radius band. -/
theorem cell_bounds {W cap j lower upper : ℕ} (wp : 0 < W) (capFits : cap ≤ 2*W)
    (low high : ℕ → ℕ) (nodes : ∀ v ≤ cap, ∀ i ≤ W,
      (low v:ℤ) ≤ cornersAt (tile W (classes W)) i v ∧
        cornersAt (tile W (classes W)) i v ≤ (high v:ℤ))
    {a c start : ℝ} (a0 : 0 < a) (fits : j+1 ≤ cap) (first : start ≤ 2*a)
    (floor : ⌊2*a⌋₊=j) (certificate : CellCertificate low high j start lower upper) :
    (lower:ℝ) ≤ normalized W a c ∧ normalized W a c ≤ (upper:ℝ) := by
  have room : ⌊2*a⌋₊+1 ≤ cap := by simpa [floor] using fits
  have phase := phase_of_clipped_corners wp capFits (fun k => (low k:ℤ)) (fun k => (high k:ℤ))
    nodes a0.le room c
  have hi : 2*a ≤ (j:ℝ)+1 := by
    have inside := Nat.lt_floor_add_one (2*a)
    rw [floor] at inside
    exact inside.le
  have loLine := lower_normalized_line (Nat.cast_nonneg lower) first hi certificate.lowStart certificate.lowEnd
  have hiLine := upper_normalized_line (by exact_mod_cast certificate.positive : (0:ℝ)<upper)
    first hi certificate.highMin
  rw [linear_eq] at loLine hiLine
  simp only [floor,Int.cast_natCast] at phase
  have lowPhase := mul_le_mul_of_nonneg_left phase.1 (by positivity : 0 ≤ 2*(Grid.Q:ℝ))
  have highPhase := mul_le_mul_of_nonneg_left phase.2 (by positivity : 0 ≤ 2*(Grid.Q:ℝ))
  unfold normalized
  rw [le_div_iff₀ (sq_pos_of_pos a0),div_le_iff₀ (sq_pos_of_pos a0)]
  constructor
  · nlinarith only [loLine,lowPhase]
  · nlinarith only [hiLine,highPhase]

/-- A constant bound on the unnormalised residual controls every larger
radius. When the proposed lower word is zero, positivity suffices. -/
theorem far_bounds {W lower upper : ℕ} {density C start a c : ℝ} (a0 : 0 < a)
    (range : start ≤ 2*a) (cost : 0 ≤ C)
    (bounded : |mass W (classes W) a c-density*a^2| ≤ C)
    (certificate : TailCertificate start density C lower upper) :
    (lower:ℝ) ≤ normalized W a c ∧ normalized W a c ≤ (upper:ℝ) := by
  have size : start^2 ≤ (2*a)^2 := pow_le_pow_left₀ certificate.positive.le range 2
  have error := div_le_div_of_nonneg_left (by positivity : 0 ≤ 4*C)
    (sq_pos_of_pos certificate.positive) size
  have scale := mul_le_mul_of_nonneg_left error (show (0:ℝ) ≤ Grid.Q by positivity)
  have comparison : (Grid.Q:ℝ)*(4*C/(2*a)^2)=(Grid.Q:ℝ)*C/a^2 := by
    field_simp
    ring
  rw [comparison] at scale
  have low := (abs_le.mp bounded).1
  have high := (abs_le.mp bounded).2
  have unit : a^2>0 := sq_pos_of_pos a0
  have mlow : (Grid.Q:ℝ)*density-(Grid.Q:ℝ)*C/a^2 ≤ normalized W a c := by
    have h : density*a^2-C ≤ mass W (classes W) a c := by linarith only [low]
    have h' := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg Grid.Q : (0:ℝ) ≤ Grid.Q)) unit.le
    unfold normalized
    convert h' using 1 <;> field_simp <;> ring
  have mhigh : normalized W a c ≤ (Grid.Q:ℝ)*density+(Grid.Q:ℝ)*C/a^2 := by
    have h : mass W (classes W) a c ≤ density*a^2+C := by linarith only [high]
    have h' := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg Grid.Q : (0:ℝ) ≤ Grid.Q)) unit.le
    unfold normalized
    convert h' using 1 <;> field_simp <;> ring
  constructor
  · rcases certificate.below with zero|directed
    · rw [zero,Nat.cast_zero]
      unfold normalized Greaves.Wheel.mass latticeTent
      positivity
    · nlinarith only [directed,mlow,scale]
  · have directed := certificate.above
    nlinarith only [directed,mhigh,scale]

/-- Uniform envelope for every larger radius after each integer radius
knot. The finite proof uses the same adjacent-cell inequality at each knot. -/
theorem suffix_bounds {W cap : ℕ} (wp : 0 < W) (capFits : cap ≤ 2*W)
    (low high suffixLow suffixHigh : ℕ → ℕ)
    (nodes : ∀ v ≤ cap, ∀ i ≤ W,
      (low v:ℤ) ≤ cornersAt (tile W (classes W)) i v ∧
        cornersAt (tile W (classes W)) i v ≤ (high v:ℤ))
    {density C : ℝ} (cost : 0 ≤ C)
    (bounded : ∀ {a : ℝ}, 0 ≤ a → ∀ c, |mass W (classes W) a c-density*a^2| ≤ C)
    (tail : TailCertificate cap density C (suffixLow cap) (suffixHigh cap))
    (step : ∀ j, 0<j → j<cap →
      CellCertificate low high j j (suffixLow j) (suffixHigh j) ∧
        suffixLow j ≤ suffixLow (j+1) ∧ suffixHigh (j+1) ≤ suffixHigh j) :
    ∀ j, 0<j → j ≤ cap → ∀ {a c : ℝ}, 0<a → (j:ℝ) ≤ 2*a →
      (suffixLow j:ℝ) ≤ normalized W a c ∧ normalized W a c ≤ (suffixHigh j:ℝ) := by
  intro j j0 jcap
  generalize remainingEq : cap-j=remaining
  induction remaining using Nat.strong_induction_on generalizing j with
  | h remaining ih =>
    intro a c a0 radius
    by_cases atCap : j=cap
    · subst j
      exact far_bounds a0 radius cost (bounded a0.le c) tail
    have inside : j<cap := lt_of_le_of_ne jcap atCap
    obtain ⟨cert,lowerOrder,upperOrder⟩ := step j j0 inside
    by_cases advance : (j:ℝ)+1 ≤ 2*a
    · have reduced : cap-(j+1)<remaining := by omega
      have deeper := ih (cap-(j+1)) reduced (j+1) (by omega) (by omega) rfl
        (c:=c) a0 (by simpa using advance)
      exact ⟨(by exact_mod_cast lowerOrder : (suffixLow j:ℝ) ≤ suffixLow (j+1)).trans deeper.1,
        deeper.2.trans (by exact_mod_cast upperOrder)⟩
    have floor : ⌊2*a⌋₊=j := (Nat.floor_eq_iff (by positivity)).mpr ⟨radius,lt_of_not_ge advance⟩
    exact cell_bounds wp capFits low high nodes a0 (by omega) radius floor cert


/-- Every address is checked at its smallest possible doubled radius. A
partial radius cell and the next suffix cover all larger radii. -/
theorem at_address {W cap ratio lower upper : ℕ} (wp : 0 < W) (capFits : cap ≤ 2*W)
    (ratioPos : 0 < ratio) (low high suffixLow suffixHigh : ℕ → ℕ)
    (nodes : ∀ v ≤ cap, ∀ i ≤ W,
      (low v:ℤ) ≤ cornersAt (tile W (classes W)) i v ∧
        cornersAt (tile W (classes W)) i v ≤ (high v:ℤ))
    {density C : ℝ} (cost : 0 ≤ C)
    (bounded : ∀ {a : ℝ}, 0 ≤ a → ∀ c, |mass W (classes W) a c-density*a^2| ≤ C)
    (suffix : ∀ j, 0 < j → j ≤ cap → ∀ {a c : ℝ}, 0 < a → (j:ℝ) ≤ 2*a →
      (suffixLow j:ℝ) ≤ normalized W a c ∧ normalized W a c ≤ (suffixHigh j:ℝ))
    (checked :
      let j := Grid.Q/ratio
      let r := (Grid.Q:ℝ)/ratio
      if cap ≤ j then TailCertificate r density C lower upper
      else CellCertificate low high j r lower upper ∧
        lower ≤ suffixLow (j+1) ∧ suffixHigh (j+1) ≤ upper)
    {a : ℝ} (a0 : 0 < a) (c : ℝ) (ratioFits : (Grid.Q:ℝ) ≤ 2*a*ratio) :
    (lower:ℝ) ≤ normalized W a c ∧ normalized W a c ≤ (upper:ℝ) := by
  let j := Grid.Q/ratio
  let r := (Grid.Q:ℝ)/ratio
  have rpos : (0:ℝ) < ratio := by exact_mod_cast ratioPos
  have covers : r ≤ 2*a := (div_le_iff₀ rpos).mpr ratioFits
  have start : (j:ℝ) ≤ r :=
    (le_div_iff₀ rpos).mpr (by exact_mod_cast Nat.div_mul_le_self Grid.Q ratio)
  change (if cap ≤ j then TailCertificate r density C lower upper
    else CellCertificate low high j r lower upper ∧ lower ≤ suffixLow (j+1) ∧
      suffixHigh (j+1) ≤ upper) at checked
  by_cases outside : cap ≤ j
  · rw [ite_eq_left outside] at checked
    exact far_bounds a0 covers cost (bounded a0.le c) checked
  rw [ite_eq_right outside] at checked
  have next : j+1 ≤ cap := Nat.succ_le_of_lt (lt_of_not_ge outside)
  by_cases pastCell : (j:ℝ)+1 ≤ 2*a
  · have deeper := suffix (j+1) (Nat.succ_pos j) next (c:=c) a0 (by simpa using pastCell)
    exact ⟨(by exact_mod_cast checked.2.1 : (lower:ℝ) ≤ suffixLow (j+1)).trans deeper.1,
      deeper.2.trans (by exact_mod_cast checked.2.2)⟩
  have floor : ⌊2*a⌋₊=j :=
    (Nat.floor_eq_iff (by positivity)).2 ⟨start.trans covers,lt_of_not_ge pastCell⟩
  exact cell_bounds wp capFits low high nodes a0 next covers floor checked.1

#print axioms at_address

#print axioms cell_bounds
#print axioms far_bounds
#print axioms suffix_bounds

end

end OppermannP2.HalfTerminalSharedWheel

