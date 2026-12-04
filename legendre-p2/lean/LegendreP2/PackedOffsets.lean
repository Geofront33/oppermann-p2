module

public import LegendreP2.PackedGeneral

@[expose] public section

namespace LegendreP2.FiniteSieve.Packed

structure Offsets where
  old : List Pair
  next : Pair

def Offsets.map (f : ℕ→ℕ) (w : Offsets) : Offsets :=
  ⟨w.old.map (Pair.map f),w.next.map f⟩

def Offsets.cell (w : Offsets) (i : ℕ) := w.map (fun z => digit z i)

def offsetCheck (f : ℕ→Offsets→Bool) (a : ℕ) : ℕ→Offsets→Bool
  | 0,w => f a (w.cell 0)
  | k+1,w =>
    let m:=2^k
    let scale:=radix^m
    offsetCheck f a k (w.map (·%scale)) && offsetCheck f (a+m) k (w.map (·/scale))

private theorem low_digit {i k : ℕ} (h : i<k) (x : ℕ) : digit (x%radix^k) i = digit x i := by
  unfold digit
  rw [←pow_mul_pow_sub radix h.le,Nat.mod_mul_right_div_self]
  apply Nat.mod_mod_of_dvd
  simpa using (pow_dvd_pow radix (by omega : 1≤k-i))

private theorem hi_digit (x i k : ℕ) : digit (x/radix^k) i = digit x (k+i) := by
  unfold digit
  rw [Nat.div_div_eq_div_mul,←pow_add]

private theorem cell_below {i k : ℕ} (h : i<k) (w : Offsets) :
    (w.map (·%radix^k)).cell i = w.cell i := by
  simp [Offsets.cell,Offsets.map,List.map_map,Function.comp_def,Pair.map,low_digit h]

private theorem cell_above (i k : ℕ) (w : Offsets) :
    (w.map (·/radix^k)).cell i = w.cell (k+i) := by
  simp [Offsets.cell,Offsets.map,List.map_map,Function.comp_def,Pair.map,hi_digit]

theorem offset_cell_ok {f : ℕ→Offsets→Bool} {a k : ℕ} {w : Offsets} (h : offsetCheck f a k w)
    {i : ℕ} (hi : i<2^k) : f (a+i) (w.cell i) := by
  induction k generalizing a w i with
  | zero =>
    have z : i=0 := by simpa using hi
    subst i
    simpa [offsetCheck] using h
  | succ k ih =>
    rw [offsetCheck,Bool.and_eq_true] at h
    by_cases hl : i<2^k
    · simpa only [cell_below hl] using ih h.1 hl
    · have h' : i-2^k<2^k := by rw [pow_succ] at hi; omega
      have eqn : 2^k+(i-2^k)=i := by omega
      simpa only [cell_above,eqn,Nat.add_assoc] using ih h.2 h'

def offsetInput (v m : ℕ) (old next : Pair) : Offsets :=
  ⟨(List.range (m+1)).map (fun j => old.map (·/radix^(j*v))),next⟩

def localTable (s v : ℕ) (w : Offsets) : Table :=
  ⟨fun x => (w.old.getD ((x-s)/v) ⟨0,0⟩).a,fun x => -((w.old.getD ((x-s)/v) ⟨0,0⟩).b:ℤ)⟩

private theorem local_read {v m j : ℕ} (hv : 0<v) (hj : j≤m) (s : ℕ) (old next : Pair) (u : Bool) :
    (localTable s v ((offsetInput v m old next).cell s)).atSign u (s+j*v) =
      (asTable old).atSign u (s+j*v) := by
  cases u <;>
    simp [localTable,Nat.mul_div_cancel _ hv,Function.comp_def,Offsets.cell,Offsets.map,offsetInput,Pair.map,List.getD_eq_getElem?_getD,
      List.getElem?_map,List.getElem?_range (by omega : j<m+1),Table.atSign,asTable,hi_digit,Nat.add_comm]

private theorem scan_local (Q top : ℕ) (b : Group) (old next : Pair) (s j : ℕ) (u : Bool)
    (hv : 0<b.score) (hj : j≤min b.size (top/b.score)) :
    scan Q b (localTable s b.score ((offsetInput b.score (min b.size (top/b.score)) old next).cell s)) u s j =
    scan Q b (asTable old) u s j := by
  have rd := fun i (hi : i≤min b.size (top/b.score)) up => local_read hv hi s old next up
  induction j with
  | zero =>
    have h := rd 0 (Nat.zero_le _) u
    have hp := rd 0 (Nat.zero_le _) true
    simp only [Nat.zero_mul,Nat.add_zero] at h hp
    change (localTable _ _ _).pos _ = (asTable old).pos _ at hp
    simp only [scan,h,hp]
  | succ j ih =>
    simp only [scan,ih (by omega),rd _ hj _]

def stagedCheck (Q top : ℕ) (b : Group) (s : ℕ) (w : Offsets) : Bool :=
  if top<s then true else
    let t:=localTable s b.score w
    decide ((best Q top b t true s,best Q top b t false s)=w.next.signed)

theorem staged_agree {Q top depth : ℕ} (b : Group) (t : Table) (old next : Pair)
    (hv : 0<b.score) (fit : top<2^depth) (previous : Agree top t old)
    (checked : offsetCheck (stagedCheck Q top b) 0 depth (offsetInput b.score (min b.size (top/b.score)) old next)) :
    Agree top (step Q top b t) next := by
  apply group_step_agree b t old next fit previous
  -- The two checkers have the same value at each in-range leaf.
  have allCells : ∀ s≤top, let w := (offsetInput b.score (min b.size (top/b.score)) old next).cell s
      (best Q top b (asTable old) true s,best Q top b (asTable old) false s)=w.next.signed := by
    intro s hs
    have h := offset_cell_ok checked (hs.trans_lt fit)
    simp only [Nat.zero_add,stagedCheck,if_neg (Nat.not_lt_of_ge hs),decide_eq_true_eq] at h
    have same (u : Bool) : best Q top b (localTable s b.score ((offsetInput b.score (min b.size (top/b.score)) old next).cell s)) u s =
        best Q top b (asTable old) u s := by
      unfold best
      split_ifs
      · simpa using local_read hv (j:=0) (m:=min b.size (top/b.score)) (Nat.zero_le _) s old next u
      · apply congrArg Prod.snd
        apply scan_local _ _ _ _ _ _ _ _ hv
        exact min_le_min le_rfl (Nat.div_le_div_right (Nat.sub_le _ _))
    rw [same true,same false] at h
    exact h
  have back {a k : ℕ} {w : Lanes} (h : ∀ i<2^k,groupCheck Q top b old (a+i) (w.atCell i)) :
      check (groupCheck Q top b old) a k w := by
    induction k generalizing a w with
    | zero => simpa [check] using h 0 (by decide)
    | succ k ih =>
      rw [check,Bool.and_eq_true]
      constructor
      · apply ih; intro i hi
        have he := h i (hi.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
        simpa [Lanes.atCell,Lanes.map,Pair.map,low_digit hi] using he
      · apply ih; intro i hi
        have le : 2^k+i<2^(k+1) := by rw [pow_succ]; omega
        simpa [Lanes.atCell,Lanes.map,Pair.map,hi_digit,Nat.add_assoc] using h _ le
  apply back
  intro s _
  by_cases hs : s≤top
  · simpa [groupCheck,Nat.not_lt_of_ge hs,Offsets.cell,Offsets.map,offsetInput,Lanes.atCell,Lanes.map,Pair.map] using allCells s hs
  · simp [groupCheck,show top<s by omega]

end LegendreP2.FiniteSieve.Packed
