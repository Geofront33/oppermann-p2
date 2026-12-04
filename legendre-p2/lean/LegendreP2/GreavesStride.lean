module

public import LegendreP2.GreavesSlice

@[expose] public section

namespace LegendreP2.Greaves
open FiniteSieve

/-- Store every d-th score. Source moduli and fee indices keep their original
units. Group scores used by this implementation are multiples of d. -/
def strideTable (d : ℕ) (t : Table) : Table := ⟨fun k=>t.pos (d*k),fun k=>t.neg (d*k)⟩
def stretch (d : ℕ) (b : Group) : Group := {b with score := d*b.score}

private theorem stride_atSign (d : ℕ) (t : Table) (u : Bool) (k : ℕ) :
    (strideTable d t).atSign u k=t.atSign u (d*k) := by cases u <;> rfl

private theorem stride_scan (Q d : ℕ) (b : Group) (t : Table) (u : Bool) (k j : ℕ) :
    scan Q b (strideTable d t) u k j=scan Q (stretch d b) t u (d*k) j := by
  induction j with
  | zero => cases u <;> rfl
  | succ j ih =>
    rw [scan,scan,ih,stride_atSign]
    simp only [stretch,addterm,Nat.mul_add];ring_nf

theorem stride_step (Q top : ℕ) {d : ℕ} (hd : 0<d) (b : Group) (t : Table) :
    step Q (top/d) b (strideTable d t)=strideTable d (step Q top (stretch d b) t) := by
  have bst (k : ℕ) (u : Bool) : best Q (top/d) b (strideTable d t) u k =
      best Q top (stretch d b) t u (d*k) := by
    simp only [best,stride_atSign,stride_scan,stretch]
    rw [←Nat.div_div_eq_div_mul,Nat.sub_mul_div]
    rfl
  have hx (k : ℕ) (u : Bool) :
      (step Q (top/d) b (strideTable d t)).atSign u k=(step Q top (stretch d b) t).atSign u (d*k) := by
    by_cases h : k≤top/d
    · have a : k<top/d+1 := by omega
      have bt := (Nat.le_div_iff_mul_le hd).mp h
      have c : d*k<top+1 := by rw [Nat.mul_comm];omega
      cases u <;> simpa [step,Table.atSign,Array.getElem?_eq_getElem,a,c] using bst k _
    · have a : ¬k<top/d+1 := by omega
      have bt := mt (Nat.le_div_iff_mul_le hd).mpr h
      have c : ¬d*k<top+1 := by rw [Nat.mul_comm];omega
      cases u <;> simp [step,Table.atSign,a,c]
  exact (Table.mk.injEq _ _ _ _).mpr ⟨funext (fun k=>hx k true),funext (fun k=>hx k false)⟩

theorem fold_stride (Q top : ℕ) {d : ℕ} (hd : 0<d) (bs : List Group) (t : Table) :
    bs.foldl (fun tab b=>step Q (top/d) b tab) (strideTable d t) =
      strideTable d (bs.foldl (fun tab b=>step Q top (stretch d b) tab) t) := by
  induction bs generalizing t with
  | nil => rfl
  | cons b bs ih => simpa [List.foldl_cons,stride_step Q top hd] using ih (step Q top (stretch d b) t)

end LegendreP2.Greaves
