import LegendreP2.JointTerminalExpressions

/-! Exact division by three using the packed evaluator's fixed power-of-two scale. -/

namespace OppermannP2.HalfTerminalQuadratic.PackedThird

open LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (Expr scalarTerm)
open LegendreP2.Joint.Terminal.Machine (unitValue)

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

abbrev block : ℕ := 67108864
abbrev multiple : ℕ := 67108863
abbrev third : ℕ := 22369621

def high (e : Expr) : Expr := .term 131072 131072 e

def remainder (e : Expr) : Expr :=
  .sub e (.term 590295801562612629504 590295801562612629504 (high e))

def smallThird (e : Expr) : Expr := .term 2932031007403 2932031007402 e

def divide (e : Expr) : Expr :=
  .add (.term 196765267187537543168 196765267187537543168 (high e)) (smallThird (remainder e))

private theorem small_third_exact {x : ℤ} (lower : -4398046511104 < x) (upper : x < 4398046511104) :
    scalarTerm 2932031007403 2932031007402 x = ceilZ x 3 := by
  unfold scalarTerm ceilZ
  change -(-(x*↑(if 0≤x then (2932031007402:ℕ) else 2932031007403))/8796093022208) = -(-x/3)
  split_ifs <;> push_cast <;> omega

private theorem high_exact (x : ℤ) : scalarTerm 131072 131072 x = ceilZ x block := by
  unfold scalarTerm ceilZ
  change -(-(x*↑(if 0≤x then (131072:ℕ) else 131072))/8796093022208) = -(-x/67108864)
  simp only [ite_self, Nat.cast_ofNat]
  omega

private theorem multiply_exact (x : ℤ) :
    scalarTerm 590295801562612629504 590295801562612629504 x = (multiple:ℤ)*x := by
  unfold scalarTerm ceilZ
  change -(-(x*↑(if 0≤x then (590295801562612629504:ℕ) else 590295801562612629504))/8796093022208) = 67108863*x
  simp only [ite_self,Nat.cast_ofNat]
  omega

private theorem add_back_exact (x : ℤ) :
    scalarTerm 196765267187537543168 196765267187537543168 x = (third:ℤ)*x := by
  unfold scalarTerm ceilZ
  change -(-(x*↑(if 0≤x then (196765267187537543168:ℕ) else 196765267187537543168))/8796093022208) = 22369621*x
  simp only [ite_self,Nat.cast_ofNat]
  omega

private theorem remainder_range {x : ℤ} (lower : -9223372036854775808 ≤ x) (upper : x ≤ 9223372036854775808) :
    -4398046511104 < x-(multiple:ℤ)*ceilZ x block ∧
    x-(multiple:ℤ)*ceilZ x block < 4398046511104 := by
  unfold ceilZ
  change -4398046511104 < x-67108863*(-(-x/67108864)) ∧ x-67108863*(-(-x/67108864)) < 4398046511104
  omega

theorem divide_at {env : ℕ → ℕ → ℕ} {count s : ℕ} {e : Expr}
    (lower : -9223372036854775808 ≤ unitValue env count s e)
    (upper : unitValue env count s e ≤ 9223372036854775808) :
    unitValue env count s (divide e) = ceilZ (unitValue env count s e) 3 := by
  simp only [divide, high, remainder, smallThird, unitValue, high_exact, multiply_exact, add_back_exact]
  obtain ⟨low, hi⟩ := remainder_range lower upper
  rw [small_third_exact low hi]
  unfold ceilZ
  change 22369621*(-(-unitValue env count s e/67108864)) +
    -(-(unitValue env count s e-67108863*(-(-unitValue env count s e/67108864)))/3) =
      -(-unitValue env count s e/3)
  omega

#print axioms divide_at

end OppermannP2.HalfTerminalQuadratic.PackedThird
