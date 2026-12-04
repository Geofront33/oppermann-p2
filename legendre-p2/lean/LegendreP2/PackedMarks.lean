module

public import LegendreP2.FirstPacked
public import LegendreP2.CompletePrimes

@[expose] public section

namespace LegendreP2.FiniteSieve.Packed
open Finset

def asTable (r : Pair) : Table := ⟨fun s => digit r.a s, fun s => -(digit r.b s:ℤ)⟩

theorem small_eq_of_agree {top : ℕ} {t : Table} {r : Pair} (h : Agree top t r) (ht : 2816≤top)
    (Y z : ℕ) : smallCost t Y z=smallCost (asTable r) Y z := by
  unfold smallCost
  apply Finset.sum_congr rfl
  intro p hp
  have hlt := (Nat.mem_primesBelow.mp (Finset.mem_filter.mp hp).1).1
  have hs := small_score_range hlt
  have eq := (Prod.mk.inj (h (smallScore p+1) (by omega))).1
  simp only [directCost,cap,eq,asTable,Pair.atCell,Pair.map]

private theorem tailScan_congr {f g : ℕ→ℕ} (a j : ℕ) (h : ∀ k, a≤k → k<a+j → f k=g k) :
    tailScan f a j=tailScan g a j := by
  induction j generalizing a with
  | zero => rfl
  | succ j ih =>
    simp only [tailScan,ih (a+1) (fun k h₁ h₂ => h k (by omega) (by omega)),
      h a le_rfl (by omega)]

theorem tail_eq_of_agree {top : ℕ} {t : Table} {r : Pair} (h : Agree top t r) {K : ℕ}
    (ht : 2816+K≤top) : tailCost t K = tailCost (asTable r) K := by
  unfold tailCost
  have same : tailScan (fun k => bucketCost t (2816+K) (2816+k)) 0 K =
      tailScan (fun k => bucketCost (asTable r) (2816+K) (2816+k)) 0 K := by
    apply tailScan_congr; intro k _ hk
    have eq := (Prod.mk.inj (h (2816+k+1) (by omega))).1
    simp only [bucketCost,cap,eq,asTable,Pair.atCell,Pair.map]
  rw [same]

/-- Add the fees at exactly the set bits, splitting the mask into two disjoint
contiguous intervals at every step. -/
def fees (f : ℕ→ℕ) (a : ℕ) : ℕ→ℕ→ℕ
  | 0,m => if m.testBit 0 then f a else 0
  | k+1,m => if m=0 then 0 else
    let width := 2^k
    fees f a k (m%2^width) + fees f (a+width) k (m >>> width)

theorem fees_spec (f : ℕ→ℕ) (a k m : ℕ) :
    fees f a k m = ∑ i ∈ range (2^k), if m.testBit i then f (a+i) else 0 := by
  induction k generalizing a m with
  | zero => simp [fees]
  | succ k ih =>
    rw [fees]
    split_ifs with hm
    · subst m; simp
    · dsimp only
      rw [ih,ih,pow_succ,Nat.mul_two,Finset.sum_range_add]
      apply congrArg₂ (·+·)
      · apply Finset.sum_congr rfl; intro i hi
        simp [Nat.testBit_mod_two_pow,Finset.mem_range.mp hi]
      · apply Finset.sum_congr rfl; intro i _
        simp [Nat.testBit_shiftRight,Nat.add_assoc]

def fee (r : Pair) (Y z p : ℕ) :=
  if z≤p then directCost (asTable r) Y p (smallScore p+1) (smallScore p) else 0

theorem fees_small (r : Pair) (Y z : ℕ) :
    fees (fee r Y z) 0 22 CompletePrimes.bits = smallCost (asTable r) Y z := by
  rw [fees_spec,smallCost,smallSet,Finset.sum_filter,Nat.primesBelow,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p hp
  have bit := CompletePrimes.bits_spec (Finset.mem_range.mp hp)
  simp only [Nat.zero_add,fee,bit]

end LegendreP2.FiniteSieve.Packed
