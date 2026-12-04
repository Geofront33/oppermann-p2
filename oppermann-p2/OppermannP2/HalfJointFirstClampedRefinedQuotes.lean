import OppermannP2.HalfJointFirstClampedRefinedPicks
import OppermannP2.HalfJointFirstRefinedPrices
import LegendreP2.JointRefinedLookup
import LegendreP2.JointStreamAffine

namespace OppermannP2.HalfJoint.FirstClamped.RefinedQuotes

open LegendreP2 FiniteSieve
open LegendreP2.Joint (linear)
open LegendreP2.Joint.Packed (amount bias view)
open LegendreP2.Joint.Packed.Refined (columns represented snapshot level)
open OppermannP2.HalfJoint.FirstClamped.Refined (pickedStage)

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

noncomputable section

def address (k : ℕ) : ℕ := (k+12728+4)/4

def raw (i x k : ℕ) : ℤ :=
  let c := columns i
  ((c.marked.cell x:ℤ)-bias) + linear ((12792:ℤ)-k-amount 0 x)
    (c.positive.cell x) (-(c.lower.cell x:ℤ))

theorem readout {i : ℕ} (bounded : i ≤ 386) (x k : ℕ) :
    raw i x k = Joint.Packed.Stream.cap (snapshot i) 12792 k x := by
  have data := represented i bounded
  simp only [raw,Joint.Packed.Stream.cap,BuchstabRead.Words.cell_eq,data.1,data.2.1,data.2.2,view] <;> rfl

def admissible (k : ℕ) : Prop :=
  pickedStage k ≤ 351 ∧ level (pickedStage k) ≤ k ∧ level (pickedStage k) ≤ 6732 ∧
    raw (pickedStage k) (address k) k ≤ (12792:ℤ)*FirstRefinedPrices.price k

instance (k : ℕ) : Decidable (admissible k) := by unfold admissible; infer_instance

def check (start length : ℕ) : Bool := (List.range' start length).all (fun k => decide (admissible k))

theorem check_cover {start length : ℕ} (checked : check start length = true) {k : ℕ}
    (lo : start ≤ k) (hi : k < start+length) : admissible k := by
  exact of_decide_eq_true (List.all_eq_true.mp checked k (List.mem_range'_1.mpr ⟨lo,hi⟩))

theorem check_join {start left right : ℕ}
    (before : check start left = true) (after : check (start+left) right = true) :
    check start (left+right) = true := by
  unfold check at *
  rw [← List.range'_append_1,List.all_append,before,after,Bool.true_and]

theorem stage323_sample : check 3520 8 = true := by decide +kernel

end
end OppermannP2.HalfJoint.FirstClamped.RefinedQuotes
