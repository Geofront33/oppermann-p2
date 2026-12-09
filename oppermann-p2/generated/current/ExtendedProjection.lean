import ExtendedLattice
import DenseProjection

/-! Packed readback for a stride-32 lattice with one terminal cell. -/

namespace OppermannP2.CoupledLattice.Packed.Extended

open LegendreP2.FiniteSieve
open SimdWords Simd.Cache
open FiniteFeeChord (latticeTop latticeLength)

/-- Gather regular addresses after a child shift and append the terminal cell. -/
def project32 (last offset dense : ℕ) : ℕ :=
  blend (last+1) (gather 32 11 (drop dense offset))
    (digit dense (offset+latticeTop last) <<< (width*(last+1)))

theorem project32_digit {last offset dense i : ℕ} (capacity : last+1 ≤ 2^11)
    (live : i < latticeLength last) :
    digit (project32 last offset dense) i = digit dense (offset+FiniteFeeChord.latticeAddress last i) := by
  by_cases regular : i ≤ last
  · have inner : i < last+1 := by omega
    rw [project32, blend_eq, mix_get, ite_eq_left inner, FiniteFeeChord.latticeAddress,
      ite_eq_left regular, gather_digit (by decide : 0<32) (inner.trans_le capacity), digit_drop]
  · have edge : i = last+1 := by unfold latticeLength at live; omega
    subst i
    rw [project32, blend_eq, mix_get, ite_eq_right (Nat.lt_irrefl _), FiniteFeeChord.latticeAddress,
      ite_eq_right (by omega : ¬ last+1 ≤ last)]
    change digit (digit dense (offset+latticeTop last) <<< (width*(last+1))) (last+1+0) = _
    rw [← digit_drop]
    simp only [drop, Nat.shiftLeft_shiftRight, digit_zero, Nat.mod_eq_of_lt (digit_lt _ _)]

def projectHard (last offset : ℕ) (dense : Words) : Words :=
  ⟨project32 last offset dense.up, project32 last offset dense.neg⟩

theorem projectHard_get {last offset i : ℕ} {dense : Words} (capacity : last+1 ≤ 2^11)
    (live : i < latticeLength last) :
    digit (projectHard last offset dense).up i = digit dense.up (offset+FiniteFeeChord.latticeAddress last i) ∧
      digit (projectHard last offset dense).neg i = digit dense.neg (offset+FiniteFeeChord.latticeAddress last i) :=
  ⟨project32_digit capacity live, project32_digit capacity live⟩

/-- Fill the root and both child projections from the same ordinary and carry columns. -/
def attachDense (last score tel nextTel : ℕ) (hard nextHard : Words) (control : StepInput) : StepInput :=
  let first := projectHard last score hard
  let second := projectHard last (2*score) hard
  {control with
    nextHard := projectHard last 0 nextHard
    nextTel := project32 last 0 nextTel
    linear := {control.linear with hard := first, telescope := project32 last score tel}
    subtract := {control.subtract with hard := first, telescope := 0}
    quadratic := {control.quadratic with hard := second, telescope := project32 last (2*score) tel}}

theorem project32_original (offset dense : ℕ) :
    project32 1063 offset dense = Packed.project32 offset dense := rfl

#print axioms project32_digit
#print axioms projectHard_get

end OppermannP2.CoupledLattice.Packed.Extended
