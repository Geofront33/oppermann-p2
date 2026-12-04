module

public import LegendreP2.DyadicSmoothDensity
public import LegendreP2.DyadicSmoothChecked35
public import LegendreP2.DyadicSmoothChecked50
public import LegendreP2.DyadicSmoothChecked100

@[expose] public section

namespace LegendreP2.DyadicSmooth.Mesh
open Real

def squarefreeRows : List Entry := row35 ++ row50 ++ row100

private theorem all_rows : squarefreeRows.all Entry.passes = true := by
  simp only [squarefreeRows,List.all_append,checked35,checked50,checked100,Bool.true_and]

/-- All 21 bounds in the squarefree smooth-modulus table. The numerator
parameter is in units of 1/300 and the density is in units of 1/10000. -/
theorem squarefree_table (theta : DyadicPrimeMass.Theta4) {r : Entry} (row : r∈squarefreeRows)
    {M z : ℝ} (hM : 0<M) (hz : 0≤z) (height : (r.height:ℝ)≤log M)
    (smooth : z≤M^((r.numerator:ℝ)/300)) :
    ((candidates M (Nat.primesLE ⌊z⌋₊)).card:ℝ)/M ≤ (r.target:ℝ)/10000 :=
  entry_cutoff theta (List.all_eq_true.mp all_rows r row) hM hz height smooth

/-- Only the three printed integers are needed to select an entry. -/
def squarefreeBounds := squarefreeRows.map fun r => (r.height,r.numerator,r.target)

theorem squarefree_density (theta : DyadicPrimeMass.Theta4) {Y a b : ℕ}
    (row : (Y,a,b)∈squarefreeBounds) {M z : ℝ} (hM : 0<M) (hz : 0≤z)
    (height : (Y:ℝ)≤log M) (smooth : z≤M^((a:ℝ)/300)) :
    ((candidates M (Nat.primesLE ⌊z⌋₊)).card:ℝ)/M ≤ (b:ℝ)/10000 := by
  obtain ⟨r,hr,h⟩ := List.mem_map.mp row
  change (r.height,r.numerator,r.target)=(Y,a,b) at h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl,rfl,rfl⟩ := h
  exact squarefree_table theta hr hM hz height smooth

end LegendreP2.DyadicSmooth.Mesh
