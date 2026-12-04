module

public import LegendreP2.NestedBucketCounts
public import LegendreP2.NestedSmallProduct
public import LegendreP2.Elementary

@[expose] public section

namespace LegendreP2.NestedElementary
open CompletePrimes NestedBucketCounts BlockSieve Finset

abbrev Q := NestedSmallProduct.scale
abbrev Poly := List ℕ × List ℕ

def divide (up : Bool) (x p : ℕ) := if up then (x+p-1)/p else x/p

def updateTail (up : Bool) (p : ℕ) : ℕ → List ℕ → List ℕ
  | _,[] => []
  | prev,x::xs => (x+divide up prev p) :: updateTail up p x xs

def update (up : Bool) (p : ℕ) : List ℕ → List ℕ
  | [] => []
  | x::xs => x :: updateTail up p x xs

def addPrime (st : Poly) (p : ℕ) : Poly := (update false p st.1,update true p st.2)

private theorem tail_len (u p prev xs) : (updateTail u p prev xs).length=xs.length := by
  induction xs generalizing prev with
  | nil => rfl
  | cons x xs ih => simp [updateTail,ih]

private theorem upd_len (u p xs) : (update u p xs).length=xs.length := by
  cases xs <;> simp [update,tail_len]

private theorem upd_zero (u p xs) : (update u p xs).getD 0 0=xs.getD 0 0 := by cases xs <;> rfl

private theorem tail_get (u p prev xs j) (hj : j<xs.length) :
    (updateTail u p prev xs).getD j 0=xs.getD j 0+divide u ((prev::xs).getD j 0) p := by
  induction xs generalizing prev j with
  | nil => simp at hj
  | cons x xs ih =>
    cases j with
    | zero => rfl
    | succ j => exact ih x j (by simpa using hj)

private theorem upd_get (u p xs j) (hj : j+1<xs.length) :
    (update u p xs).getD (j+1) 0=xs.getD (j+1) 0+divide u (xs.getD j 0) p := by
  cases xs with
  | nil => simp at hj
  | cons x xs => exact tail_get u p x xs j (by simpa using hj)

def encloses (d : ℕ) (B : Finset ℕ) (st : Poly) := st.1.length = d+1 ∧ st.2.length = d+1 ∧
  ∀ j≤d, (st.1.getD j 0:ℝ) ≤ Q*coeff B j ∧ Q*coeff B j ≤ (st.2.getD j 0:ℝ)

private theorem round_pair (lo hi : ℕ) {x : ℝ} (hl : (lo:ℝ) ≤ x) (hh : x ≤ hi)
    {p : ℕ} (hp : 0<p) :
    (divide false lo p:ℝ) ≤ (p:ℝ)⁻¹*x ∧ (p:ℝ)⁻¹*x ≤ (divide true hi p:ℝ) := by
  have hpr : (0:ℝ) < p := by exact_mod_cast hp
  rw [inv_mul_eq_div]
  apply And.intro
  · apply (le_div_iff₀ hpr).mpr
    exact (show (divide false lo p:ℝ)*p ≤ lo by exact_mod_cast Nat.div_mul_le_self lo p).trans hl
  · apply (div_le_iff₀ hpr).mpr
    apply hh.trans
    have h : hi ≤ (divide true hi p)*p := by
      rw [Nat.mul_comm]; exact (ceilDiv_le_iff_le_mul hp).mp (le_refl (hi ⌈/⌉ p))
    exact_mod_cast h

private theorem coeff0 (B : Finset ℕ) : coeff B 0=1 := by simp [coeff,divisor]

theorem insert_sound {d : ℕ} {B : Finset ℕ} {st : Poly} (h : encloses d B st)
    {p : ℕ} (hfresh : p∉B) (hp : p.Prime) : encloses d (insert p B) (addPrime st p) := by
  obtain ⟨hlen,hlen',hb⟩ := h
  refine ⟨(upd_len ..).trans hlen,(upd_len ..).trans hlen',?_⟩
  intro j hj
  cases j with
  | zero => simpa only [addPrime,upd_zero,coeff0] using hb 0 (Nat.zero_le _)
  | succ j =>
    change ((update false p st.1).getD (j+1) 0:ℝ) ≤ _ ∧ _ ≤ ((update true p st.2).getD (j+1) 0:ℝ)
    rw [upd_get _ _ _ _ (by omega),upd_get _ _ _ _ (by omega),coeff_insert _ _ _ hfresh,
      Nat.cast_add,Nat.cast_add,mul_add]
    rw [show (Q:ℝ)*((p:ℝ)⁻¹*coeff B j)=(p:ℝ)⁻¹*(Q*coeff B j) by ring]
    have h0 := hb (j+1) hj
    have h1 := hb j (by omega)
    have hr := round_pair _ _ h1.1 h1.2 hp.pos
    exact ⟨add_le_add h0.1 hr.1,add_le_add h0.2 hr.2⟩

def start (d : ℕ) : Poly := (Q::List.replicate d 0,Q::List.replicate d 0)

private theorem start_sound (d : ℕ) : encloses d ∅ (start d) := by
  refine ⟨by simp [start],by simp [start],?_⟩
  intro j hj
  cases j with
  | zero => simp [start,coeff0]
  | succ j =>
    have he : (∅ : Finset ℕ).powersetCard (j+1)=∅ := Finset.powersetCard_eq_empty.mpr (by simp)
    have hjd : j < d := by omega
    simp [start,coeff,he,hjd]

private theorem fold_sound (xs : List ℕ) (hx : xs.Nodup) (pr : ∀ p∈xs, p.Prime)
    (d : ℕ) (st : Poly) (B : Finset ℕ) (h : encloses d B st) (fresh : ∀ p∈xs, p∉B) :
    encloses d (B∪xs.toFinset) (xs.foldl addPrime st) := by
  induction xs generalizing B st with
  | nil => simpa using h
  | cons p ps ih =>
    have hnod := List.nodup_cons.mp hx
    have v := ih hnod.2 (fun q hq => pr q (by simp [hq])) (addPrime st p) (insert p B)
      (insert_sound h (fresh p (by simp)) (pr p (by simp))) (fun q hq => by
        rw [mem_insert]; exact not_or.mpr ⟨fun e => hnod.1 (e ▸ hq),fresh q (by simp [hq])⟩)
    simpa only [List.foldl_cons,List.toFinset_cons,Finset.insert_union,Finset.union_insert] using v

def scan : ℕ → ℕ → ℕ → Poly → Poly
  | 0,a,m,st => if m.testBit 0 then addPrime st a else st
  | k+1,a,m,st => if m=0 then st else
    let w:=2^k
    scan k (a+w) (m >>> w) (scan k a (m%2^w) st)

theorem scan_list (k a m st) : scan k a m st=(members k a m).foldl addPrime st := by
  induction k generalizing a m st with
  | zero => rw [scan,members]; split <;> simp
  | succ k ih => rw [scan,members]; split <;> simp [List.foldl_append,ih]

private theorem set_interval (j k : ℕ) (hk : width j ≤ 2^k) :
    (members k (cut j) (word j)).toFinset = bucket (j+1) := by
  ext p
  rw [List.mem_toFinset,mem_members,bucket_interval,mem_filter,mem_Ico]
  simp only [word,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Bool.and_eq_true,decide_eq_true_eq]
  have hwidth : width j = cut (j+1)-cut j := rfl
  constructor
  · rintro ⟨hl,_,hd,hb⟩
    exact ⟨⟨hl,by omega⟩,by simpa [Nat.add_sub_of_le hl] using hb⟩
  · rintro ⟨⟨lo,hi⟩,hb⟩
    exact ⟨lo,by omega,by omega,by simpa [Nat.add_sub_of_le lo] using hb⟩

theorem scan_sound (j d k) (hk : width j ≤ 2^k) :
    encloses d (bucket (j+1)) (scan k (cut j) (word j) (start d)) := by
  let xs := members k (cut j) (word j)
  have he : xs.toFinset=bucket (j+1) := set_interval j k hk
  have hp (p) (h : p∈xs) : p.Prime :=
    ((bucket_spec p _).mp (he ▸ (List.mem_toFinset.mpr h))).1
  have v := fold_sound xs (members_sorted .. |>.nodup) hp d (start d) ∅ (start_sound d) (by simp)
  simpa only [scan_list,Finset.empty_union,he] using v

end LegendreP2.NestedElementary
