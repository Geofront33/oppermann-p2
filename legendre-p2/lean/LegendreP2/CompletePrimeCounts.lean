module

public import LegendreP2.CompletePrimes

@[expose] public section

namespace LegendreP2.CompletePrimes
open Finset

/-- Four bits per possible byte store its count of set bits. -/
def byteCount (m : ℕ) := (0x8776766576656554766565546554544376656554655454436554544354434332766565546554544365545443544343326554544354434332544343324332322176656554655454436554544354434332655454435443433254434332433232216554544354434332544343324332322154434332433232214332322132212110 >>> (4*(m%256)))%16

private theorem byte_counts : ∀ i : Fin 256,
    byteCount i = ∑ j ∈ range 8, ((i:ℕ).testBit j).toNat := by decide +kernel

private theorem byte_count_spec (m : ℕ) :
    byteCount m = ∑ j ∈ range 8, (m.testBit j).toNat := by
  have h := byte_counts ⟨m%256,Nat.mod_lt _ (by decide)⟩
  simp only [byteCount,Nat.mod_mod] at h ⊢
  rw [h]
  apply sum_congr rfl
  intro i hi
  rw [show 256 = 2^8 by decide,Nat.testBit_mod_two_pow]
  simp [mem_range.mp hi]

/-- Recursively split the bitmap until reaching a byte. -/
def countBits : ℕ → ℕ → ℕ
  | 0,m => byteCount m
  | k+1,m =>
    let width := 8*2^k
    countBits k (m%2^width) + countBits k (m >>> width)

theorem countBits_spec (k m : ℕ) : countBits k m = ∑ i ∈ range (8*2^k), (m.testBit i).toNat := by
  induction k generalizing m with
  | zero => simpa [countBits] using byte_count_spec m
  | succ k ih =>
    rw [countBits,ih,ih,pow_succ,Nat.mul_two,Nat.mul_add,sum_range_add]
    congr 1
    · apply sum_congr rfl
      intro i hi
      simp [mem_range.mp hi]
    · simp

theorem cardinal (top : ℕ) (ht : top ≤ limit) :
    (primeSet top).card = countBits 19 (bits%2^top) := by
  rw [countBits_spec]
  change _ = ∑ i ∈ range limit, (((bits%2^top).testBit i).toNat)
  have hsum (T : Finset ℕ) (m : ℕ) : (T.filter (fun p => m.testBit p)).card =
      ∑ p ∈ T, (m.testBit p).toNat := by
    calc
      _ = ∑ p ∈ T, if m.testBit p then (1:ℕ) else 0 := by
        simpa only [Nat.cast_id] using (sum_boole (R:=ℕ) (fun p => m.testBit p = true) T).symm
      _ = _ := by
        apply sum_congr rfl
        intro p _
        cases m.testBit p <;> rfl
  rw [primeSet,hsum]
  apply sum_subset_zero_on_sdiff (range_mono ht)
  · intro p hp
    simp only [mem_sdiff,mem_range] at hp
    simp [hp.2]
  · intro p hp
    simp [mem_range.mp hp]

/-- Ordered enumeration uses a balanced split of the packed bitmap and
skips every all-zero subtree. -/
def members : ℕ → ℕ → ℕ → List ℕ
  | 0,a,m => if m.testBit 0 then [a] else []
  | k+1,a,m =>
    if m = 0 then [] else
    let w := 2^k
    members k a (m%2^w) ++ members k (a+w) (m >>> w)

theorem mem_members (k a m p : ℕ) :
    p ∈ members k a m ↔ a ≤ p ∧ p < a+2^k ∧ m.testBit (p-a) = true := by
  induction k generalizing a m with
  | zero =>
    rw [members]
    by_cases h : m.testBit 0
    · simp only [h, if_true,List.mem_singleton,pow_zero]
      constructor
      · rintro rfl; simp [h]
      · rintro ⟨lo,hi,_⟩; omega
    · rw [if_neg h]
      simp only [List.not_mem_nil,pow_zero,false_iff]
      rintro ⟨lo,hi,hb⟩
      exact h (by simpa only [show p-a=0 by omega] using hb)
  | succ k ih =>
    rw [members]
    by_cases hm : m=0
    · simp [hm]
    · simp only [if_neg hm , List.mem_append,ih,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,
        Bool.and_eq_true,decide_eq_true_eq,pow_succ,Nat.mul_two]
      generalize 2^k = w
      have he (hl : a+w ≤ p) : w+(p-(a+w))=p-a := by omega
      constructor
      · rintro (⟨lo,hi,_,hb⟩ | ⟨lo,hi,hb⟩)
        · exact ⟨lo,by omega,hb⟩
        · exact ⟨by omega,by omega,he lo ▸ hb⟩
      · rintro ⟨lo,hi,hb⟩
        by_cases left : p < a+w
        · exact .inl ⟨lo,left,by omega,hb⟩
        · have hl : a+w ≤ p := by omega
          exact .inr ⟨hl,by omega,(he hl).symm ▸ hb⟩

theorem members_sorted (k a m : ℕ) : (members k a m).Pairwise (· < ·) := by
  induction k generalizing a m with
  | zero => rw [members]; split <;> simp
  | succ k ih =>
    rw [members]; split
    · simp
    · apply List.pairwise_append.mpr
      refine ⟨ih ..,ih ..,?_⟩
      intro p hp q hq
      exact ((mem_members ..).mp hp).2.1.trans_le ((mem_members ..).mp hq).1

def primeList (top : ℕ) := members 22 0 (bits%2^top)

theorem primeList_spec {top : ℕ} (ht : top ≤ limit) (p : ℕ) :
    p ∈ primeList top ↔ p < top ∧ p.Prime := by
  simp only [primeList,mem_members,Nat.zero_le,zero_add,Nat.sub_zero,Nat.testBit_mod_two_pow,
    Bool.and_eq_true,decide_eq_true_eq,true_and]
  change p < limit ∧ p < top ∧ bits.testBit p = true ↔ _
  constructor
  · rintro ⟨hl,ht,hb⟩; exact ⟨ht,(bits_spec hl).mp hb⟩
  · rintro ⟨hl,hp⟩; exact ⟨hl.trans_le ht,hl,(bits_spec (hl.trans_le ht)).mpr hp⟩

theorem primeList_sorted (top : ℕ) : (primeList top).Pairwise (· < ·) := members_sorted ..

theorem primeList_set {top : ℕ} (ht : top ≤ limit) : (primeList top).toFinset = primeSet top := by
  ext p
  simp only [List.mem_toFinset,primeList_spec ht,primeSet_spec ht]

def scoredList (j : ℕ) := (primeList smallLimit).filter (fun p => score p == j)

theorem scoredList_set (j : ℕ) : (scoredList j).toFinset = bucket j := by
  ext p
  simp only [scoredList,bucket,List.mem_toFinset,List.mem_filter,Finset.mem_filter,beq_iff_eq,
    primeList_spec (by decide +kernel : smallLimit ≤ limit), primeSet_spec (by decide +kernel : smallLimit ≤ limit)]

end LegendreP2.CompletePrimes
