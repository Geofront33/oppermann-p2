module

public import LegendreP2.PackedMarks

@[expose] public section

namespace LegendreP2.FiniteSieve.Packed

private theorem scan_eq_of_agree {top : ℕ} {t : Table} {r : Pair} (h : Agree top t r)
    (Q : ℕ) (b : Group) (u : Bool) (s j : ℕ) (hs : s+j*b.score≤top) :
    scan Q b t u s j = scan Q b (asTable r) u s j := by
  have read (v : Bool) (i : ℕ) (hi : i≤top) : t.atSign v i = (asTable r).atSign v i := by
    have eq := Prod.mk.inj (h i hi)
    cases v <;> simp [Table.atSign,asTable,eq.1,eq.2,Pair.atCell,Pair.map,Pair.signed]
  induction j with
  | zero =>
    have hr := read true s (by simpa using hs)
    change t.pos s=(asTable r).pos s at hr
    simp only [scan,hr,read u s (by simpa using hs)]
  | succ j ih =>
    have hl : s+j*b.score≤top := by rw [Nat.succ_mul] at hs; omega
    simp only [scan,ih hl,read _ _ hs]

private theorem best_eq_of_agree {top : ℕ} {t : Table} {r : Pair} (h : Agree top t r)
    (Q : ℕ) (b : Group) (u : Bool) (s : ℕ) (hs : s≤top) :
    best Q top b t u s = best Q top b (asTable r) u s := by
  unfold best
  split_ifs
  · have eq := Prod.mk.inj (h s hs)
    cases u <;> simp [Table.atSign,asTable,eq.1,eq.2,Pair.atCell,Pair.map,Pair.signed]
  · apply congrArg Prod.snd
    apply scan_eq_of_agree h
    have h := (Nat.mul_le_mul_right b.score (min_le_right b.size ((top-s)/b.score))).trans
      (Nat.div_mul_le_self (top-s) b.score)
    omega

def groupCheck (Q top : ℕ) (b : Group) (old : Pair) (s : ℕ) (w : Lanes) : Bool :=
  if top<s then true else
    decide ((best Q top b (asTable old) true s,best Q top b (asTable old) false s)=w.next.signed)

/-- Packed verification of a Bonferroni stage for every finite prime block
size, with both signed minima reconstructed independently. -/
theorem group_step_agree {Q top depth : ℕ} (b : Group) (t : Table) (old next : Pair)
    (fit : top<2^depth) (previous : Agree top t old)
    (checked : check (groupCheck Q top b old) 0 depth ⟨⟨0,0⟩,⟨0,0⟩,next⟩) :
    Agree top (step Q top b t) next := by
  intro s hs
  have h := cell_ok checked (hs.trans_lt fit)
  simp only [groupCheck,Nat.zero_add,if_neg (Nat.not_lt_of_ge hs),decide_eq_true_eq] at h
  have hb : s<top+1 := by omega
  simp only [step,Array.getElem?_eq_getElem,Array.size_ofFn,hb,Array.getElem_ofFn,Option.getD_some,
    best_eq_of_agree previous Q b true s hs,best_eq_of_agree previous Q b false s hs]
  exact h

end LegendreP2.FiniteSieve.Packed
