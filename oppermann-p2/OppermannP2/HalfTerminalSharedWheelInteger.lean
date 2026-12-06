import OppermannP2.HalfTerminalSharedWheelAddress

/-! Integer checks for the memory-sized, reusable wheel radius ledger. -/

namespace OppermannP2.HalfTerminalSharedWheel

open LegendreP2 FiniteSieve

def checkCell (low high : ℕ → ℕ) (j a b L U : ℕ) : Bool :=
  let m := lineSlope high j
  let v := lineIntercept high j
  let n := lineSlope low j
  let k := lineIntercept low j
  let e : ℤ := j+1
  decide (0 < U ∧
    (L:ℤ)*a^2 ≤ n*a*b+k*b^2 ∧
    (L:ℤ)*e^2 ≤ n*e+k ∧
    (if m*b ≤ 2*(U:ℤ)*a then m*a*b+v*b^2 ≤ (U:ℤ)*a^2
     else if 2*(U:ℤ)*e ≤ m then m*e+v ≤ (U:ℤ)*e^2
     else m^2+4*(U:ℤ)*v ≤ 0))

theorem cell_of_check {low high : ℕ → ℕ} {j a b L U : ℕ}
    (h : checkCell low high j a b L U=true) (denom : 0 < b) (room : a ≤ (j+1)*b) :
    CellCertificate low high j ((a:ℝ)/b) L U := by
  dsimp [checkCell] at h
  obtain ⟨up,lowLeft,lowRight,upper⟩ := of_decide_eq_true h
  let m : ℝ := lineSlope high j
  let v : ℝ := lineIntercept high j
  let n : ℝ := lineSlope low j
  let k : ℝ := lineIntercept low j
  let e : ℝ := j+1
  let r : ℝ := (a:ℝ)/b
  have bp : 0 < (b:ℝ) := by exact_mod_cast denom
  have upos : 0 < (U:ℝ) := by exact_mod_cast up
  have across : r ≤ e := (div_le_iff₀ bp).mpr (by dsimp only [e]; exact_mod_cast room)
  have startLow : (L:ℝ)*r^2 ≤ n*r+k := by
    have integer : (L:ℝ)*(a:ℝ)^2 ≤ n*a*b+k*(b:ℝ)^2 := by
      dsimp only [n,k]
      exact_mod_cast lowLeft
    dsimp only [r]
    field_simp
    nlinarith only [integer]
  have endLow : (L:ℝ)*e^2 ≤ n*e+k := by
    dsimp only [e,n,k]
    exact_mod_cast lowRight
  refine ⟨up,startLow,endLow,?_⟩
  change m*max r (min e (m/(2*U)))+v ≤ (U:ℝ)*(max r (min e (m/(2*U))))^2
  by_cases first : lineSlope high j*(b:ℤ) ≤ 2*(U:ℤ)*a
  · have bound : m/(2*(U:ℝ)) ≤ r := by
      have integer : m*(b:ℝ) ≤ 2*(U:ℝ)*a := by dsimp only [m]; exact_mod_cast first
      dsimp only [r]
      rw [div_le_div_iff₀ (by positivity : 0 < 2*(U:ℝ)) bp]
      nlinarith only [integer]
    rw [min_eq_right (bound.trans across),max_eq_left bound]
    have aCell : lineSlope high j*(a:ℤ)*b+lineIntercept high j*(b:ℤ)^2 ≤ (U:ℤ)*a^2 :=
      by simpa only [ite_eq_left first] using upper
    have integer : m*a*b+v*(b:ℝ)^2 ≤ (U:ℝ)*(a:ℝ)^2 := by
      dsimp only [m,v]
      exact_mod_cast aCell
    dsimp only [r]
    field_simp
    nlinarith only [integer]
  by_cases last : 2*(U:ℤ)*(j+1) ≤ lineSlope high j
  · have cast : 2*(U:ℝ)*e ≤ m := by dsimp only [e,m]; exact_mod_cast last
    have below : e ≤ m/(2*(U:ℝ)) := by
      apply (le_div_iff₀ (by positivity : 0 < 2*(U:ℝ))).mpr
      linarith only [cast]
    rw [min_eq_left below,max_eq_right across]
    have endCast : lineSlope high j*(j+1)+lineIntercept high j ≤ (U:ℤ)*(j+1)^2 :=
      by simpa only [ite_eq_right first,ite_eq_left last] using upper
    dsimp only [e,m,v]
    exact_mod_cast endCast
  have left : r ≤ m/(2*(U:ℝ)) := by
    have integer : 2*(U:ℝ)*a ≤ m*b := by
      dsimp only [m]
      exact_mod_cast (le_of_lt (lt_of_not_ge first))
    dsimp only [r]
    rw [div_le_div_iff₀ bp (by positivity : 0 < 2*(U:ℝ))]
    nlinarith only [integer]
  have right : m/(2*(U:ℝ)) ≤ e := by
    have integer : m ≤ 2*(U:ℝ)*e := by
      dsimp only [m,e]
      exact_mod_cast (le_of_lt (lt_of_not_ge last))
    apply (div_le_iff₀ (by positivity : 0 < 2*(U:ℝ))).mpr
    linarith only [integer]
  rw [min_eq_right right,max_eq_right left]
  have vertex : (lineSlope high j)^2+4*(U:ℤ)*lineIntercept high j ≤ 0 :=
    by simpa only [ite_eq_right first,ite_eq_right last] using upper
  have integer : m^2+4*(U:ℝ)*v ≤ 0 := by dsimp only [m,v]; exact_mod_cast vertex
  field_simp
  nlinarith only [integer,mul_le_mul_of_nonneg_left integer upos.le]

def checkTail30030 (a b L U : ℕ) : Bool :=
  decide (0 < a ∧
    (L=0 ∨ 1001*L*a^2+Grid.Q*4004*7406*b^2 ≤ Grid.Q*192*a^2) ∧
    Grid.Q*(192*a^2+4004*7406*b^2) ≤ 1001*U*a^2)

theorem tail30030_of_check {a b L U : ℕ} (h : checkTail30030 a b L U=true) (denom : 0 < b) :
    TailCertificate ((a:ℝ)/b) (192/1001) 7406 L U := by
  obtain ⟨numerator,lo,hi⟩ := of_decide_eq_true h
  have ap : (0:ℝ)<a := by exact_mod_cast numerator
  have bp : (0:ℝ)<b := by exact_mod_cast denom
  refine ⟨div_pos ap bp, ?_, ?_⟩
  · rcases lo with zero|positive
    · exact Or.inl zero
    apply Or.inr
    have candidate : 1001*(L:ℝ)*(a:ℝ)^2+(Grid.Q:ℝ)*4004*7406*(b:ℝ)^2 ≤ 
        (Grid.Q:ℝ)*192*(a:ℝ)^2 := by exact_mod_cast positive
    field_simp
    nlinarith only [candidate]
  have candidate : (Grid.Q:ℝ)*(192*(a:ℝ)^2+4004*7406*(b:ℝ)^2) ≤ 
      1001*(U:ℝ)*(a:ℝ)^2 := by exact_mod_cast hi
  field_simp
  nlinarith only [candidate]

#print axioms cell_of_check
#print axioms tail30030_of_check

end OppermannP2.HalfTerminalSharedWheel

