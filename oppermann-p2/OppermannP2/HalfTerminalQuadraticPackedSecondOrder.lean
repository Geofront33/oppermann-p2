import OppermannP2.HalfTerminalQuadraticPackedAbove

/-! The late order-two offer, with its original integer rounding. -/

namespace OppermannP2.HalfTerminalQuadratic.PackedSecondOrder

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (Expr scalarTerm)
open LegendreP2.Joint.Terminal.Machine (unitValue)
open PackedProgram (slot)

set_option Elab.async false
set_option maxRecDepth 55000
set_option maxHeartbeats 0

private def negative (e : Expr) : Expr := .sub (.num 0) e
private def twice (e : Expr) : Expr := .add e e

def firstTarget (trim m weight : ℕ) : Expr :=
  let drift := Expr.sub (PackedAbove.residual trim m 0) (.num weight)
  negative (.term (Grid.Q/2) (Grid.Q/2) (negative (.add drift (twice drift))))

def secondTarget (trim m weight : ℕ) : Expr :=
  .sub (twice (firstTarget trim m weight)) (PackedAbove.residual trim m 0)

private theorem round_half (x : ℤ) : -scalarTerm (Grid.Q/2) (Grid.Q/2) (-x) = x/2 := by
  unfold scalarTerm ceilZ
  change -(-(-(-x*↑(if 0≤-x then (4398046511104:ℕ) else 4398046511104))/8796093022208)) = x/2
  simp only [ite_self,Nat.cast_ofNat]
  omega

theorem first_target_at {env : ℕ → ℕ → ℕ} {count s trim m weight a : ℕ}
    (anchor : Rebate.residual trim s m = a) (lower : weight≤a) (upper : a<3*weight) :
    unitValue env count s (firstTarget trim m weight) = (firstResidual 2 a weight : ℤ) := by
  simp only [firstTarget, negative, twice, unitValue, PackedAbove.residual_at, Nat.add_zero, anchor, zero_sub]
  rw [round_half]
  unfold firstResidual
  rw [min_eq_right (by omega)]
  omega

theorem second_target_at {env : ℕ → ℕ → ℕ} {count s trim m weight a M : ℕ}
    (anchor : Rebate.residual trim s m = a) (lower : 2*weight<a) (upper : a<3*weight) (hits : 3≤M) :
    unitValue env count s (secondTarget trim m weight) =
      (secondResidual 2 a (firstResidual 2 a weight) M : ℤ) := by
  simp only [secondTarget,twice,unitValue,PackedAbove.residual_at,Nat.add_zero,anchor,
    first_target_at anchor (by omega) upper]
  rw [quadratic_second_two lower (by omega)]
  simp only [ite_eq_right (by omega : M≠2)]
  have room : 0 < firstResidual 2 a weight := by
    unfold firstResidual
    omega
  have ordered : a≤2*firstResidual 2 a weight := by
    unfold firstResidual
    omega
  rw [Nat.cast_sub ordered, Nat.cast_mul]
  push_cast
  ring

def termOne (trim level score m : ℕ) (g : Group) : Expr :=
  .term (g.low 1) (g.high 1)
    (PackedAbove.above trim level score (firstTarget trim m (score-2*trim)) false)

def termTwo (trim level score m : ℕ) (g : Group) : Expr :=
  .term (g.low 2) (g.high 2)
    (PackedAbove.above trim level (2*score) (secondTarget trim m (score-2*trim)) true)

def offer (trim level m : ℕ) (g : Group) : Expr :=
  .add (.add (.get (slot m true) 0) (PackedThird.divide (twice (termOne trim level g.score m g))))
    (PackedThird.divide (termTwo trim level g.score m g))

def finish (m : ℕ) : Expr :=
  .add (.add (.get (slot m true) 0) (PackedThird.divide (.get 24 0)))
    (PackedThird.divide (.get 25 0))

theorem finish_at {env : ℕ → ℕ → ℕ} {count s m : ℕ}
    (oneLower : -9223372036854775808 ≤ unitValue env count s (.get 24 0))
    (oneUpper : unitValue env count s (.get 24 0) ≤ 9223372036854775808)
    (twoLower : -9223372036854775808 ≤ unitValue env count s (.get 25 0))
    (twoUpper : unitValue env count s (.get 25 0) ≤ 9223372036854775808) :
    unitValue env count s (finish m) = unitValue env count s (.get (slot m true) 0) +
      ceilZ (unitValue env count s (.get 24 0)) 3 + ceilZ (unitValue env count s (.get 25 0)) 3 := by
  change unitValue env count s (.get (slot m true) 0) +
    unitValue env count s (PackedThird.divide (.get 24 0)) +
    unitValue env count s (PackedThird.divide (.get 25 0)) = _
  rw [PackedThird.divide_at oneLower oneUpper,PackedThird.divide_at twoLower twoUpper]

theorem finish_eq_offer {env cached : ℕ → ℕ → ℕ} {count s trim level m : ℕ} {g : Group}
    (base : unitValue cached count s (.get (slot m true) 0) =
      unitValue env count s (.get (slot m true) 0))
    (one : unitValue cached count s (.get 24 0) =
      2*unitValue env count s (termOne trim level g.score m g))
    (two : unitValue cached count s (.get 25 0) =
      unitValue env count s (termTwo trim level g.score m g))
    (oneLo : -9223372036854775808 ≤ unitValue cached count s (.get 24 0))
    (oneHi : unitValue cached count s (.get 24 0) ≤ 9223372036854775808)
    (twoLo : -9223372036854775808 ≤ unitValue cached count s (.get 25 0))
    (twoHi : unitValue cached count s (.get 25 0) ≤ 9223372036854775808) :
    unitValue cached count s (finish m) = unitValue env count s (offer trim level m g) := by
  have double :
      unitValue env count s (twice (termOne trim level g.score m g)) = unitValue cached count s (.get 24 0) := by
    rw [one]
    simp only [twice,unitValue]
    ring
  rw [finish_at oneLo oneHi twoLo twoHi,base]
  change _ = unitValue env count s (.get (slot m true) 0) +
    unitValue env count s (PackedThird.divide (twice (termOne trim level g.score m g))) +
    unitValue env count s (PackedThird.divide (termTwo trim level g.score m g))
  rw [PackedThird.divide_at (double.symm ▸ oneLo) (double.symm ▸ oneHi),
    PackedThird.divide_at (two ▸ twoLo) (two ▸ twoHi), double, ←two]

private theorem scalarTerm_eq_addterm (g : Group) (j : ℕ) (z : ℤ) :
    scalarTerm (g.low j) (g.high j) z = addterm Grid.Q g z j := by
  rfl

theorem offer_at {env : ℕ → ℕ → ℕ} {count s trim level m M a : ℕ}
    {g : Group} {old : TerminalWords}
    (reads : PackedAbove.Reads env count old) (channel : m<4)
    (fits : s+2*g.score<count) (positive : 0 < level) (beginning : level ≤ s+g.score)
    (anchor : Rebate.residual trim s m=a) (lower : 2*(g.score-2*trim)<a)
    (upper : a<3*(g.score-2*trim)) (hits : 3≤M)
    (firstAbove : Rebate.residual trim (s+g.score) 3 < firstResidual 2 a (g.score-2*trim))
    (secondAbove : Rebate.residual trim (s+2*g.score) 3 <
      secondResidual 2 a (firstResidual 2 a (g.score-2*trim)) M)
    (oneLower : -9223372036854775808 ≤ 2*unitValue env count s (termOne trim level g.score m g))
    (oneUpper : 2*unitValue env count s (termOne trim level g.score m g) ≤ 9223372036854775808)
    (twoLower : -9223372036854775808 ≤ unitValue env count s (termTwo trim level g.score m g))
    (twoUpper : unitValue env count s (termTwo trim level g.score m g) ≤ 9223372036854775808) :
    unitValue env count s (offer trim level m g) =
      Rebate.quadratic trim old false Grid.Q 2 level s m a (g.score-2*trim) M g := by
  have one := PackedAbove.above_at reads (by omega : s+g.score<count) positive beginning firstAbove
    (first_target_at anchor (by omega) upper) false
  have two := PackedAbove.above_at reads fits positive (by omega : level ≤ s+2*g.score) secondAbove
    (second_target_at anchor lower upper hits) true
  have readable : s<count := by omega
  have boundsOne :
      -9223372036854775808 ≤ unitValue env count s (twice (termOne trim level g.score m g)) ∧
      unitValue env count s (twice (termOne trim level g.score m g)) ≤ 9223372036854775808 := by
    simp only [twice,unitValue]
    omega
  unfold offer
  rw [unitValue,unitValue,PackedThird.divide_at boundsOne.1 boundsOne.2,
    PackedThird.divide_at twoLower twoUpper]
  simp only [unitValue, Nat.add_zero, ite_eq_left readable, reads.mark m channel _ readable,
    twice, termOne, termTwo, scalarTerm_eq_addterm, one, two, Rebate.quadratic, price]
  unfold ceilZ
  omega

#print axioms offer_at

end OppermannP2.HalfTerminalQuadratic.PackedSecondOrder
