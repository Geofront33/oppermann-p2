module

public import LegendreP2.GreavesWheelCorners
public import LegendreP2.GreavesWheelResidualData
public import LegendreP2.GreavesWheelGridEnvelope

@[expose] public section

namespace LegendreP2.Greaves.Wheel.Full
open Finset
noncomputable section
set_option maxHeartbeats 500000

theorem phase_bounds : Phase 2310 classes (fun j=>(lower j:ℝ)) (fun j=>(upper j:ℝ)) :=
  fun _ _ a0 aw c0 cw=>phase a0 aw c0 cw

theorem residual {a : ℝ} (a0 : 0≤a) (c : ℝ) :
    -19545600≤16*(((2310:ℕ):ℝ)*mass 2310 classes a c-480*a^2) ∧
      16*(((2310:ℕ):ℝ)*mass 2310 classes a c-480*a^2)≤19515360 := by
  have h : ∀x : ℝ,0≤x→x≤2310→∀y : ℝ,
      -(4*4886400)≤16*(((2310:ℕ):ℝ)*mass 2310 classes x y-classes.card*x^2) ∧
        16*(((2310:ℕ):ℝ)*mass 2310 classes x y-classes.card*x^2)≤4*4878720+classes.card := by
    intro x xpos xmax y
    have nodes (j : ℕ) (hj : j≤2*2310+1) :
        -(4886400:ℝ)≤2*(2310:ℝ)*(lower j:ℝ)-classes.card*(j:ℝ)^2 ∧
          2*(2310:ℝ)*(upper j:ℝ)-classes.card*(j:ℝ)^2≤4878720 := by
      rw [class_count];exact node_bounds j hj
    simpa only [neg_mul,Nat.cast_ofNat] using
      @phase_residual 2310 (by decide) classes _ _ phase_bounds 4886400 4878720 nodes x xpos xmax y
  have out:=residual_all (by decide : 0<2310) classes h a0 c
  rw [class_count] at out
  norm_num at out
  simpa only [Nat.cast_ofNat] using out

end
end LegendreP2.Greaves.Wheel.Full
