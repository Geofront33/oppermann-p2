import CoupledPackedBridge
import DenseProjection

/-! The compact mark coordinates follow one translated lattice. The
exceptional endpoint is included in both addressing conventions. -/

namespace OppermannP2.CoupledLattice.Packed

open LegendreP2.Joint.Packed (view)
open HalfTerminalQuadratic CoupledSingleton

def latticeLength : ℕ := regularCount+1

def roundedIndex (s : ℕ) : ℕ := min regularCount ((s+31)/32)

theorem roundedIndex_lt (s : ℕ) : roundedIndex s < latticeLength := by
  exact Nat.lt_succ_of_le (Nat.min_le_left _ _)

theorem latticeAddress_round (s : ℕ) : latticeAddress (roundedIndex s) = round32 s := by
  unfold latticeAddress roundedIndex round32
  have h : terminalHigh=34047 := rfl
  have h' : regularCount=1064 := rfl
  have h'' : terminalAddress=34047 := rfl
  rw [h,h',h'']
  by_cases within : (s+31)/32 < 1064
  · rw [min_eq_right within.le, ite_eq_left within, min_eq_right (by omega)]
  · have beyond : 1064 ≤ (s+31)/32 := by omega
    rw [min_eq_left beyond, ite_eq_right (lt_irrefl _), min_eq_left (by omega)]

theorem lane_of_address {s : ℕ} (kept : kept32 s) (live : s≤terminalHigh) :
    ∃ i < latticeLength, latticeAddress i = s :=
  ⟨roundedIndex s, roundedIndex_lt s, (latticeAddress_round s).trans (round32_self kept live)⟩

def childMove (offset : ℕ) : ℕ := (offset+31)/32

theorem roundedIndex_child {i offset : ℕ} (positive : 0<offset)
    (live : latticeAddress i+offset ≤ terminalHigh) :
    roundedIndex (latticeAddress i+offset) = childMove offset+i := by
  unfold latticeAddress terminalHigh terminalAddress regularCount at live
  have inside : i < 1064 := by split at live <;> omega
  simp only [ite_eq_left inside] at live
  rw [show latticeAddress i = 32*i from ite_eq_left inside]
  change min 1064 ((32*i+offset+31)/32) = (offset+31)/32+i
  have index : (32*i+offset+31)/32 = (offset+31)/32+i := by omega
  rw [index, min_eq_right (by omega)]

theorem child_mark {i offset mark : ℕ} (positive : 0<offset)
    (live : latticeAddress i+offset ≤ terminalHigh) :
    view (shiftMark latticeLength (childMove offset) mark) i =
      view mark (roundedIndex (latticeAddress i+offset)) := by
  have index := roundedIndex_child positive live
  have fits := roundedIndex_lt (latticeAddress i+offset)
  rw [index] at fits ⊢
  exact shiftMark_view (by omega)

def livePrefix (offset : ℕ) : ℕ :=
  if offset≤terminalHigh then (terminalHigh-offset)/32+1 else 0

theorem livePrefix_exact {i offset : ℕ} (positive : 0<offset) :
    (i < livePrefix offset) ↔ latticeAddress i+offset≤terminalHigh := by
  unfold livePrefix latticeAddress terminalHigh terminalAddress regularCount
  by_cases fit : offset≤34047
  · rw [ite_eq_left fit]
    by_cases inside : i < 1064
    · rw [ite_eq_left inside]
      omega
    · rw [ite_eq_right inside]
      omega
  · rw [ite_eq_right fit]
    split <;> omega

theorem rootIndex {i : ℕ} (live : i<latticeLength) :
    roundedIndex (latticeAddress i) = i := by
  change i<1065 at live
  by_cases inside : i<1064
  · rw [show latticeAddress i = 32*i from ite_eq_left inside]
    change min 1064 ((32*i+31)/32) = i
    rw [show (32*i+31)/32=i by omega, min_eq_right inside.le]
  · have edge : i=1064 := by omega
    subst i
    decide

theorem roundedIndex_round (s : ℕ) : roundedIndex (round32 s) = roundedIndex s := by
  rw [← latticeAddress_round s]
  exact rootIndex (roundedIndex_lt s)

theorem lattice_live (i : ℕ) : latticeAddress i ≤ terminalHigh := by
  unfold latticeAddress terminalHigh terminalAddress regularCount
  split <;> omega

#print axioms child_mark
#print axioms livePrefix_exact

end OppermannP2.CoupledLattice.Packed
