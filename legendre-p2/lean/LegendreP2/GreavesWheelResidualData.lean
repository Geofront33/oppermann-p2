module

public import LegendreP2.GreavesWheelInputs

@[expose] public section

namespace LegendreP2.Greaves.Wheel.Full
open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

private theorem count_image (P : Finset ℕ) : (P.image (fun x : ℕ=>(x:ℤ))).card=P.card :=
  card_image_of_injective _ Int.ofNat_injective

private theorem count_residues : (residues 2310 primes).card=480 := by rfl

theorem class_count : classes.card=480 :=
  (count_image (residues 2310 primes)).trans count_residues

private def valid (j : ℕ) := decide (480*j^2≤4620*lower j+4886400 ∧
    4620*upper j≤480*j^2+4878720)

private theorem nodes_checked : (List.range 4622).all valid=true := by rfl

theorem node_bounds (j : ℕ) (hj : j≤4621) :
    -(4886400:ℝ)≤2*(2310:ℝ)*(lower j:ℝ)-480*(j:ℝ)^2 ∧
    2*(2310:ℝ)*(upper j:ℝ)-480*(j:ℝ)^2≤4878720 := by
  have test:=List.all_eq_true.mp nodes_checked j (List.mem_range.mpr (by omega))
  obtain ⟨l,u⟩:=of_decide_eq_true test
  have l' : 480*(j:ℝ)^2≤4620*(lower j:ℝ)+4886400 := by exact_mod_cast l
  have u' : 4620*(upper j:ℝ)≤480*(j:ℝ)^2+4878720 := by exact_mod_cast u
  constructor <;> linarith only [l',u']

end LegendreP2.Greaves.Wheel.Full
