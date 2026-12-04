module

public import LegendreP2.GreavesFee

@[expose] public section

namespace LegendreP2.Greaves
open FiniteSieve

/-- C++ copies its two hard table arrays starting at the left edge of each packet. -/
def slice (t : Table) (left : ℕ) : Table := ⟨fun k=>t.pos (left+k),fun k=>t.neg (left+k)⟩

private theorem atSign_slice (t : Table) (l k : ℕ) (u : Bool) :
    (slice t l).atSign u k=t.atSign u (l+k) := by cases u <;> rfl

private theorem scan_slice (Q : ℕ) (b : Group) (t : Table) (l k : ℕ) (u : Bool) (j : ℕ) :
    scan Q b (slice t l) u k j = scan Q b t u (l+k) j := by
  induction j with
  | zero => cases u <;> rfl
  | succ j ih => simp only [scan,ih,atSign_slice,Nat.add_assoc]

private theorem best_slice (Q top : ℕ) (b : Group) (t : Table) (l k : ℕ) (u : Bool) :
    best Q (top-l) b (slice t l) u k = best Q top b t u (l+k) := by
  simp only [best,scan_slice,atSign_slice,Nat.sub_sub]

/-- The entire local array equals the restriction of the dense recurrence.
This preserves the local index k+1-left, even after multiple softened blocks. -/
theorem step_slice (Q top : ℕ) (b : Group) (t : Table) {l : ℕ} (hl : l≤top) :
    step Q (top-l) b (slice t l)=slice (step Q top b t) l := by
  have hx (u : Bool) (k : ℕ) :
      (step Q (top-l) b (slice t l)).atSign u k=(step Q top b t).atSign u (l+k) := by
    by_cases h : k≤top-l
    · have a : k<top-l+1 := by omega
      have c : l+k<top+1 := by omega
      cases u <;> simpa [step,Table.atSign,Array.getElem?_eq_getElem,a,c] using
        best_slice Q top b t l k _
    · have a : ¬ k<top-l+1 := by omega
      have c : ¬ l+k<top+1 := by omega
      cases u <;> simp [step,Table.atSign,a,c]
  exact Table.mk.injEq _ _ _ _ |>.mpr ⟨funext (hx true),funext (hx false)⟩

theorem fold_slice (Q top : ℕ) (bs : List Group) (t : Table) {l : ℕ} (hl : l≤top) :
    bs.foldl (fun tab b => step Q (top-l) b tab) (slice t l) =
      slice (bs.foldl (fun tab b => step Q top b tab) t) l := by
  induction bs generalizing t with
  | nil => rfl
  | cons b bs ih => simpa [List.foldl_cons,step_slice Q top b t hl] using ih (step Q top b t)

/-- For an admitted block, the original clamped integer numerator is exactly
J-Y-right-v, and its two outward roundings use this rational rate. -/
theorem alpha_eq_rate {J Y right v : ℕ} (hr : right<Y) (rough : J≤2*Y+v)
    (inPacket : Y+right+v≤J) :
    alpha ((J:ℝ)-2*Y) Y right v = ((J-(Y+right+v):ℕ):ℝ)/(Y-right:ℕ) := by
  have h : 0<(Y:ℝ)-right := sub_pos.mpr (by exact_mod_cast hr)
  rw [Nat.cast_sub inPacket,Nat.cast_sub hr.le]
  push_cast
  have a : (J:ℝ)≤2*Y+v := by exact_mod_cast rough
  have b : (Y:ℝ)+right+v≤J := by exact_mod_cast inPacket
  have e : 1-((v:ℝ)-(J-2*Y))/(Y-right)=(J-(Y+right+v))/(Y-right) := by
    field_simp; ring
  unfold alpha
  rw [e,min_eq_right ((div_le_one h).mpr (by linarith)),max_eq_right (div_nonneg (by linarith) h.le)]

end LegendreP2.Greaves
