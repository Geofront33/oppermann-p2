import OppermannP2.HalfTerminalSharedWheelSeed

/-! Enlarge a wheel using bounds at two radii of the same half-tent. -/

namespace OppermannP2.HalfTerminalSharedWheel

open LegendreP2
open Greaves.Wheel (mass)
open private classes2310 residual2310 from OppermannP2.HalfTerminalSharedWheel

noncomputable section

def twiceMass (W : ℕ) (r c : ℝ) : ℝ := 2*mass W (classes W) (r/2) c

theorem twiceMass_addPrime {W q : ℕ} (wp : 0<W) (pq : q.Prime) (cop : q.Coprime W)
    (r c : ℝ) : twiceMass (W*q) r c=twiceMass W r c-(q:ℝ)*twiceMass W (r/q) (c/q) := by
  unfold twiceMass
  rw [add_prime wp pq cop,show r/2/(q:ℝ)=r/q/2 by ring]
  ring

theorem twiceMass_addPrime_enclosure {W q : ℕ} (wp : 0<W) (pq : q.Prime) (cop : q.Coprime W)
    {r c L U l u : ℝ} (wide : L ≤ twiceMass W r c ∧ twiceMass W r c ≤ U)
    (narrow : l ≤ twiceMass W (r/q) (c/q) ∧ twiceMass W (r/q) (c/q) ≤ u) :
    L-(q:ℝ)*u ≤ twiceMass (W*q) r c ∧ twiceMass (W*q) r c ≤ U-(q:ℝ)*l := by
  rw [twiceMass_addPrime wp pq cop]
  exact ⟨sub_le_sub wide.1 (mul_le_mul_of_nonneg_left narrow.2 (Nat.cast_nonneg _)),
    sub_le_sub wide.2 (mul_le_mul_of_nonneg_left narrow.1 (Nat.cast_nonneg _))⟩

theorem twiceMass2310_cell {r c : ℝ} {j : ℕ} (live : j < 2309)
    (left : (j:ℝ) ≤ r) (right : r < (j:ℝ)+1) :
    let low := fun k => (Greaves.Wheel.Full.lower k:ℝ)
    let high := fun k => (Greaves.Wheel.Full.upper k:ℝ)
    Greaves.Wheel.Blend low j (r-j) ≤ twiceMass 2310 r c ∧
      twiceMass 2310 r c ≤ Greaves.Wheel.Blend high j (r-j) := by
  have r0 := (Nat.cast_nonneg j : (0:ℝ) ≤ j).trans left
  have cap : (j:ℝ) ≤ 2309 := by exact_mod_cast live.le
  have rwheel : r/2 ≤ 2310 := by linarith only [cap,right]
  have floor : ⌊r⌋₊=j := (Nat.floor_eq_iff r0).mpr ⟨left,right⟩
  obtain ⟨t,t0,tMax,centers⟩ := Greaves.Wheel.reduce_center (by decide : 0<2310) c
  have bound := Greaves.Wheel.Full.phase_bounds (r/2) t (by positivity) rwheel t0 tMax
  have double : 2*(r/2)=r := by ring
  rw [twiceMass,centers,←classes2310]
  simpa only [double,floor] using bound

theorem twiceMass2310_residual {r : ℝ} (positive : 0≤r) (c : ℝ) :
    (16/77:ℝ)*r^2/2-1058 ≤ twiceMass 2310 r c ∧
      twiceMass 2310 r c ≤ (16/77:ℝ)*r^2/2+1058 := by
  obtain ⟨lower,upper⟩ := abs_le.mp (residual2310 (show 0≤r/2 by positivity) c)
  unfold twiceMass
  constructor <;> nlinarith only [lower,upper]

theorem quadratic_nonneg_between {a b x A B C : ℝ} (left : a ≤ x) (right : x ≤ b)
    (atLeft : 0 ≤ A*a^2+B*a+C) (atRight : 0 ≤ A*b^2+B*b+C)
    (atVertex : ∀ v, 0<A → v= -B/(2*A) → a ≤ v → v ≤ b → 0 ≤ A*v^2+B*v+C) :
    0 ≤ A*x^2+B*x+C := by
  by_cases slope : 0<A
  · have check : let v := max a (min b ((-B)/(2*A)))
        (-B)*v+(-C) ≤ A*v^2 := by
      let v := (-B)/(2*A)
      have ab := left.trans right
      by_cases below : v ≤ a
      · change (-B)*max a (min b v)+(-C) ≤ A*(max a (min b v))^2
        rw [min_eq_right (below.trans ab),max_eq_left below]
        linarith only [atLeft]
      by_cases above : b ≤ v
      · change (-B)*max a (min b v)+(-C) ≤ A*(max a (min b v))^2
        rw [min_eq_left above,max_eq_right ab]
        linarith only [atRight]
      have av : a ≤ v := (lt_of_not_ge below).le
      have vb : v ≤ b := (lt_of_not_ge above).le
      change (-B)*max a (min b v)+(-C) ≤ A*(max a (min b v))^2
      rw [min_eq_right vb,max_eq_right av]
      linarith only [atVertex v slope rfl av vb]
    have result := upper_normalized_line slope left right check
    linarith only [result]
  have slope' : 0 ≤ -A := by linarith
  have result := lower_normalized_line slope' left right
    (show (-A)*a^2 ≤ B*a+C by linarith only [atLeft])
    (show (-A)*b^2 ≤ B*b+C by linarith only [atRight])
  linarith only [result]

#print axioms twiceMass_addPrime_enclosure
#print axioms twiceMass2310_cell
#print axioms twiceMass2310_residual
#print axioms quadratic_nonneg_between

end

end OppermannP2.HalfTerminalSharedWheel
