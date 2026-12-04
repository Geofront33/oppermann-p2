import OppermannP2.Analytic.D9GeometricRun

/-! Directed integer fees for the common geometric sums. -/

namespace OppermannP2.D9CoarseProfile

open Real BrunBudget

def runNumerator (count : ℕ) : ℕ := (250^count-177^count)*250
def runDenominator (count : ℕ) : ℕ := 73*250^count

private theorem denominator_pos (count : ℕ) : 0<runDenominator count := by
  unfold runDenominator
  positivity

theorem run_fraction_eq (count : ℕ) :
    (runNumerator count:ℝ)/runDenominator count=(1-(177/250:ℝ)^count)/(1-177/250) := by
  have order : (177:ℕ)^count ≤ 250^count := Nat.pow_le_pow_left (by decide) _
  have nonzero : (250:ℝ)^count≠0 := pow_ne_zero _ (by norm_num)
  unfold runNumerator runDenominator
  rw [Nat.cast_mul,Nat.cast_sub order,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,div_pow]
  norm_num only [Nat.cast_ofNat]
  field_simp

def runDebit (endpoint count : ℕ) : ℕ := scaleWord endpoint (runNumerator count) (runDenominator count)

theorem runDebit_sound (endpoint count : ℕ) :
    value endpoint*((1-(177/250:ℝ)^count)/(1-177/250))≤value (runDebit endpoint count) := by
  rw [←run_fraction_eq,mul_comm]
  exact scaleWord_sound endpoint _ _ (denominator_pos _)

theorem lengthFactor_square {p j : ℕ} (fits : j≤p) :
    lengthFactor p j^2=((2:ℝ)^(p-j)+1)/(2:ℝ)^(p-j) := by
  have exponent : (j:ℝ)-p = -((p-j:ℕ):ℝ) := by rw [Nat.cast_sub fits]; ring
  have nonnegative : 0≤1+binaryPower ((j:ℝ)-p) := add_nonneg zero_le_one (binaryPower_pos _).le
  unfold lengthFactor
  rw [sq_sqrt nonnegative,exponent,binaryPower,rpow_neg (by norm_num),rpow_natCast]
  field_simp

/-- The candidate's square certifies an ordinary D7 run fee without
evaluating a square root inside the kernel. -/
theorem ordinaryRunDebit_sound {endpoint count start last j quote : ℕ}
    (leftFits : j ≤ start) (rightFits : j ≤ last)
    (check : (endpoint*runNumerator count)^2*(2^(start-j)+1)*2^(last-j) ≤
      (quote*runDenominator count)^2*2^(start-j)*(2^(last-j)+1)) :
    (value endpoint*(lengthFactor start j/lengthFactor last j))*
      ((1-(177/250:ℝ)^count)/(1-177/250))≤value quote := by
  let x : ℝ := 2^(start-j)
  let y : ℝ := 2^(last-j)
  let d : ℝ := runDenominator count
  let c : ℝ := runNumerator count
  let Q : ℝ := unit
  have dx : 0<x := by dsimp [x]; positivity
  have dy : 0<y := by dsimp [y]; positivity
  have dd : 0<d := Nat.cast_pos.mpr (denominator_pos count)
  have qPos : 0<Q := by dsimp [Q]; positivity
  have yp : 0<y+1 := by linarith
  have natEvidence : ((endpoint:ℝ)*c)^2*(x+1)*y≤((quote:ℝ)*d)^2*x*(y+1) := by
    dsimp only [x,y,d,c]
    exact_mod_cast check
  rw [←run_fraction_eq]
  apply le_of_sq_le_sq _ (by unfold value; positivity)
  have leftSquare : (value endpoint*(lengthFactor start j/lengthFactor last j)*(c/d))^2=
      (((endpoint:ℝ)*c)^2*(x+1)*y)/(Q^2*d^2*x*(y+1)) := by
    simp only [mul_pow,div_pow,lengthFactor_square leftFits,lengthFactor_square rightFits]
    change ((endpoint:ℝ)/Q)^2*((x+1)/x/((y+1)/y))*(c^2/d^2)=_
    field_simp [dx.ne',dy.ne',dd.ne',qPos.ne',yp.ne']
  have rightSquare : (value quote)^2=(((quote:ℝ)*d)^2*x*(y+1))/(Q^2*d^2*x*(y+1)) := by
    change ((quote:ℝ)/Q)^2=_
    field_simp [dx.ne',dd.ne',qPos.ne',yp.ne']
  rw [leftSquare,rightSquare]
  exact div_le_div_of_nonneg_right natEvidence (by positivity)

#print axioms runDebit_sound
#print axioms ordinaryRunDebit_sound

end OppermannP2.D9CoarseProfile
