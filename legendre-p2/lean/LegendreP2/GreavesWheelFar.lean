module

public import LegendreP2.GreavesFullWheel
public import LegendreP2.GreavesWheelBandBase

@[expose] public section

namespace LegendreP2.Greaves.Wheel.Full
open FiniteSieve
set_option maxHeartbeats 700000
set_option maxRecDepth 12000
attribute [local irreducible] classes mass

def farPositive (x : ℕ) : ℤ :=
  ceilZ (16*480*(Grid.Q:ℤ)^2+4*19515360*(x:ℤ)^2) (16*2310*Grid.Q)
def farNegative (x : ℕ) : ℤ :=
  ceilZ (-(16*480*(Grid.Q:ℤ)^2)+4*19545600*(x:ℤ)^2) (16*2310*Grid.Q)

/-- The periodic residual controls every radius, including those larger
than the wheel period. -/
theorem far_sharp {a : ℝ} (ap : 0<a) (c : ℝ) {x : ℕ}
    (hx : (Grid.Q:ℝ)≤2*a*x) :
    (Grid.Q:ℝ)*mass 2310 classes a c/a^2≤farPositive x ∧
    -((Grid.Q:ℝ)*mass 2310 classes a c/a^2)≤farNegative x := by
  obtain ⟨l,u⟩:=residual ap.le c
  have sq:=mul_self_le_mul_self (Nat.cast_nonneg Grid.Q : (0:ℝ)≤Grid.Q) hx
  have pb:=ceilZ_bound (16*480*(Grid.Q:ℤ)^2+4*19515360*(x:ℤ)^2) (by decide : 0<16*2310*Grid.Q)
  have nb:=ceilZ_bound (-(16*480*(Grid.Q:ℤ)^2)+4*19545600*(x:ℤ)^2) (by decide : 0<16*2310*Grid.Q)
  push_cast at pb nb
  constructor
  · apply le_trans _ pb
    rw [div_le_div_iff₀ (sq_pos_of_pos ap) (by norm_num [Grid.Q])]
    norm_num [Grid.Q] at l u sq ⊢
    nlinarith only [u,sq]
  · apply le_trans _ nb
    rw [←neg_div,div_le_div_iff₀ (sq_pos_of_pos ap) (by norm_num [Grid.Q])]
    norm_num [Grid.Q] at l u sq ⊢
    nlinarith only [l,sq]

private theorem constant_period {a m : ℝ} (aw : 2310≤a)
    (l : -19545600≤16*(2310*m-480*a^2)) (u : 16*(2310*m-480*a^2)≤19515360) :
    (1826887857212:ℝ)≤8796093022208*m/a^2 ∧ 8796093022208*m/a^2≤1828629972148 := by
  have ap : 0<a := by linarith
  have sq:=pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2310) aw 2
  rw [le_div_iff₀ (sq_pos_of_pos ap),div_le_iff₀ (sq_pos_of_pos ap)]
  norm_num at sq
  constructor <;> linarith only [l,u,sq]

theorem past_period {a : ℝ} (aw : 2310≤a) (c : ℝ) :
    (far.low:ℝ)≤(Grid.Q:ℝ)*mass 2310 classes a c/a^2 ∧
      (Grid.Q:ℝ)*mass 2310 classes a c/a^2≤(far.high:ℝ) := by
  obtain ⟨l,u⟩:=residual (by linarith : 0≤a) c
  rw [show far.low=1826887857212 by rfl, show far.high=1828629972148 by rfl,
    show Grid.Q=8796093022208 by rfl]
  simpa only [Nat.cast_ofNat] using constant_period aw l u

end LegendreP2.Greaves.Wheel.Full
