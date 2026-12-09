import SharedFeeGeometry

/-! Dense carry and ordinary columns share the physical horizon, while
the marked column needs only the lattice points and the terminal word. -/

namespace OppermannP2.FiniteFeeChord

abbrev latticeTop (last : ℕ) : ℕ := 32*last+31
abbrev latticeLength (last : ℕ) : ℕ := last+2

def latticeAddress (last i : ℕ) : ℕ := if i ≤ last then 32*i else latticeTop last

def latticeIndex (last s : ℕ) : ℕ := min (last+1) ((s+31)/32)

theorem latticeIndex_lt (last s : ℕ) : latticeIndex last s < latticeLength last := by
  unfold latticeIndex latticeLength
  omega

theorem latticeAddress_live (last i : ℕ) : latticeAddress last i ≤ latticeTop last := by
  unfold latticeAddress latticeTop
  split <;> omega

theorem latticeAddress_index (last s : ℕ) :
    latticeAddress last (latticeIndex last s)=min (latticeTop last) (nextLattice s) := by
  unfold latticeAddress latticeIndex latticeTop nextLattice
  by_cases regular : (s+31)/32 ≤ last
  · rw [min_eq_right (by omega : (s+31)/32 ≤ last+1), ite_eq_left regular, min_eq_right (by omega)]
  · rw [min_eq_left (by omega : last+1 ≤ (s+31)/32), ite_eq_right (by omega), min_eq_left (by omega)]

theorem latticeIndex_address {last i : ℕ} (live : i < latticeLength last) :
    latticeIndex last (latticeAddress last i)=i := by
  unfold latticeIndex latticeAddress latticeLength latticeTop at *
  split <;> omega

theorem lattice_reaches {last s : ℕ} (live : s ≤ latticeTop last)
    (stored : s%32=0 ∨ s=latticeTop last) :
    latticeAddress last (latticeIndex last s)=s := by
  rw [latticeAddress_index]
  rcases stored with regular | terminal
  · unfold nextLattice at *
    omega
  · subst s
    unfold latticeTop nextLattice
    omega

theorem latticeIndex_child {last i step : ℕ} (positive : 0 < step)
    (live : latticeAddress last i+step ≤ latticeTop last) :
    latticeIndex last (latticeAddress last i+step)=(step+31)/32+i := by
  have regular : i ≤ last := by
    unfold latticeAddress at live
    split at live <;> omega
  unfold latticeIndex latticeAddress latticeTop at *
  rw [ite_eq_left regular] at live ⊢
  omega

def livePrefix (last step : ℕ) : ℕ :=
  if step ≤ latticeTop last then (latticeTop last-step)/32+1 else 0

theorem livePrefix_exact {last i step : ℕ} (positive : 0 < step) :
    i < livePrefix last step ↔ latticeAddress last i+step ≤ latticeTop last := by
  unfold livePrefix latticeAddress latticeTop
  split <;> split <;> omega

#print axioms latticeAddress_index
#print axioms latticeIndex_child
#print axioms livePrefix_exact

end OppermannP2.FiniteFeeChord
