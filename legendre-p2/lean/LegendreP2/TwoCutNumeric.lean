module

public import LegendreP2.SimdReadLiterals
public import LegendreP2.FiniteRow
public import LegendreP2.BuchstabTwoCut

@[expose] public section

namespace LegendreP2.BuchstabTwoCut
open FiniteSieve

/-- One integer charge bound at each score with the two separate sieve tables. -/
def scoreFee (J Y R : ℕ) (t u : Table) (k : ℕ) :=
  Elementary.up (cap t (k+1)*ordinary J Y R k) Y +
    Elementary.up (cap u (k+1)*rebate J Y R k) Y

/-- Each actual small prime allows one unit for rounding up. -/
def smallFee (f : ℕ→ℕ) (bs : List ReciprocalBin) : ℕ :=
  (bs.map fun b => b.count+f b.score*b.mass/2^70).sum

def highFee (K : ℕ) (f : ℕ→ℕ) :=
  let state := tailScan (fun j => f (2816+j)) 0 K
  state.2+Elementary.up (400000*state.1) ((69*22)^3)

private theorem scan_eq (f : ℕ→ℕ) (a j : ℕ) :
    tailScan f a j = (MarkBuckets.suffix f a j, ∑ i∈Finset.range j,
      Elementary.up (MarkBuckets.suffix f (a+i) (j-i)) (2816+(a+i))) := by
  induction j generalizing a with
  | zero => simp [tailScan,MarkBuckets.suffix]
  | succ j ih =>
    rw [tailScan,ih,MarkBuckets.suffix,Finset.sum_range_succ']
    simp only [Nat.add_zero,Nat.sub_zero,Nat.add_sub_add_right]
    congr 2
    apply Finset.sum_congr rfl
    intro i _
    rw [show a+1+i=a+(i+1) by omega]

theorem highFee_eq (K : ℕ) (f : ℕ→ℕ) : highFee K f=MarkBuckets.total K (fun j => f (2816+j)) := by
  simp [highFee,scan_eq,MarkBuckets.total,MarkBuckets.envelope]

def net (t u : Table) (bs : List ReciprocalBin) : ℤ :=
  let f := scoreFee 21936 10912 2432 t u
  let base := -ceilZ (t.neg 0*(3*10912-21936)) 10912
  base-smallFee f bs-highFee 8096 f-spanSquareCost Grid.Q (2^17) 10920 10960

end LegendreP2.BuchstabTwoCut
