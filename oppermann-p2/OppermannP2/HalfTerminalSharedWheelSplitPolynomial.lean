import OppermannP2.HalfTerminalSharedWheelSplit

/-! Clear the denominators in each quadratic test for the split wheel. -/

namespace OppermannP2.HalfTerminalSharedWheel.Split

structure Polynomial where
  quadratic : ℤ
  linear : ℤ
  constant : ℤ

def Polynomial.sub (p q : Polynomial) : Polynomial :=
  ⟨p.quadratic-q.quadratic,p.linear-q.linear,p.constant-q.constant⟩

def Polynomial.scale (d : ℤ) (p : Polynomial) : Polynomial :=
  ⟨d*p.quadratic,d*p.linear,d*p.constant⟩

noncomputable def Polynomial.eval (p : Polynomial) (x : ℝ) : ℝ :=
  (p.quadratic:ℝ)*x^2+(p.linear:ℝ)*x+p.constant

theorem Polynomial.eval_sub (p q : Polynomial) (x : ℝ) :
    (p.sub q).eval x=p.eval x-q.eval x := by
  simp only [Polynomial.sub,Polynomial.eval,Int.cast_sub]
  ring

theorem Polynomial.eval_scale (d : ℤ) (p : Polynomial) (x : ℝ) :
    (p.scale d).eval x=(d:ℝ)*p.eval x := by
  simp only [Polynomial.scale,Polynomial.eval,Int.cast_mul]
  ring

def Polynomial.check (p : Polynomial) (a b e : ℕ) : Bool :=
  let A := p.quadratic
  let B := p.linear
  let C := p.constant
  decide (0 ≤ A*(a:ℤ)^2+B*a*b+C*(b:ℤ)^2 ∧ 0 ≤ A*(e:ℤ)^2+B*e+C ∧
    ((0 < A ∧ 2*A*a < -B*b ∧ -B < 2*A*e) → B^2 ≤ 4*A*C))

theorem Polynomial.check_sound {p : Polynomial} {a b e : ℕ} (denom : 0 < b)
    (passed : p.check a b e=true) {x : ℝ} (left : (a:ℝ)/b ≤ x) (right : x ≤ e) :
    0 ≤ p.eval x := by
  let A : ℝ := p.quadratic
  let B : ℝ := p.linear
  let C : ℝ := p.constant
  let r : ℝ := (a:ℝ)/b
  have bp : 0 < (b:ℝ) := by exact_mod_cast denom
  obtain ⟨atLeft,atRight,vertex⟩ := of_decide_eq_true passed
  have start : 0 ≤ A*r^2+B*r+C := by
    have cast : 0 ≤ A*(a:ℝ)^2+B*a*b+C*(b:ℝ)^2 := by
      dsimp only [A,B,C]
      exact_mod_cast atLeft
    dsimp only [r]
    field_simp
    nlinarith only [cast]
  have finish : 0 ≤ A*(e:ℝ)^2+B*e+C := by
    dsimp only [A,B,C]
    exact_mod_cast atRight
  refine quadratic_nonneg_between left right start finish ?_
  intro v Ap eq low high
  rcases eq_or_lt_of_le low with equal | less
  · simpa only [← equal] using start
  rcases eq_or_lt_of_le high with equal | less'
  · simpa only [equal] using finish
  have ap : 0 < p.quadratic := by exact_mod_cast Ap
  have divLeft : a/(b:ℝ) < -B/(2*A) := by rw [← eq]; exact less
  have divRight : -B/(2*A) < e := by rw [← eq]; exact less'
  have left' : 2*p.quadratic*a < -p.linear*b := by
    rw [div_lt_div_iff₀ bp (by positivity : 0 < 2*A)] at divLeft
    dsimp only [A,B] at divLeft
    exact_mod_cast (by linarith only [divLeft] : (2:ℝ)*(p.quadratic:ℝ)*a < -(p.linear:ℝ)*b)
  have right' : -p.linear < 2*p.quadratic*e := by
    rw [div_lt_iff₀ (by positivity : 0 < 2*A)] at divRight
    dsimp only [A,B] at divRight
    exact_mod_cast (by linarith only [divRight] : -(p.linear:ℝ) < 2*(p.quadratic:ℝ)*e)
  have discriminant : B^2 ≤ 4*A*C := by
    dsimp only [A,B,C]
    exact_mod_cast vertex ⟨ap,left',right'⟩
  change v = -B/(2*A) at eq
  change 0 ≤ A*v^2+B*v+C
  have expression : A*(-B/(2*A))^2+B*(-B/(2*A))+C=(4*A*C-B^2)/(4*A) := by
    have nonzero : A ≠ 0 := ne_of_gt Ap
    field_simp [nonzero]
    ring
  rw [eq,expression]
  exact div_nonneg (sub_nonneg.mpr discriminant) (by positivity)

#print axioms Polynomial.check_sound

end OppermannP2.HalfTerminalSharedWheel.Split
