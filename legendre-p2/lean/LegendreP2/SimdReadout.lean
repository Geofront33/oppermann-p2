module

public import LegendreP2.SimdStage

@[expose] public section

namespace LegendreP2.FiniteSieve.Simd
open Packed (Pair)

def clipped (o : Ops) (top : ℕ) (w : Pair) : Table where
  pos i := if i ≤ top then (wordTable o w).pos i else 0
  neg i := if i ≤ top then (wordTable o w).neg i else 0

private theorem row_eq_clipped {o : Ops} (E : ℕ) (bs : Bins) (hbs : bs≠[]) (w : Pair)
    (h : Agrees o (E+127+512) (row E bs) w) : row E bs = clipped o (E+127+512) w := by
  have eq' (i : ℕ) :
      (row E bs).pos i = (clipped o (E+127+512) w).pos i ∧
      (row E bs).neg i = (clipped o (E+127+512) w).neg i := by
    by_cases hi : i≤E+127+512
    · simpa only [clipped,if_pos hi] using h i hi
    · rcases bs with _|⟨⟨v,ps⟩,xs⟩
      · contradiction
      · have large : ¬i<E+127+512+1 := by omega
        simp [clipped,hi,row,run,step,large]
  cases hr : row E bs with
  | mk p n =>
    simp only [hr] at eq'
    exact congrArg₂ Table.mk (funext fun i => (eq' i).1) (funext fun i => (eq' i).2)

/-- Read the twelve snapshots of one vectorized 1,273-stage kernel run. -/
def readout (o : Ops) (tables : ℕ → Pair) : Bool :=
  let scored := scoreList (CompletePrimes.primeList CompletePrimes.limit)
  (List.range 12).all fun j =>
    let k := 8+j
    let t := shiftTable (10920-lastExponent k) (clipped o (10920+127+512) (tables j))
    groupChecked k (2^70) t (reciprocalBins (2^70) (2^k) scored)

/-- The bit-sieved prime list gives exactly the original ordered bins. -/
theorem autoBins_bitmap {z : ℕ} (hz : z ≤ CompletePrimes.limit) :
    autoBins z = layout (CompletePrimes.primeList z).reverse := by
  unfold autoBins primeList
  apply congrArg layout
  apply congrArg List.reverse
  apply List.Pairwise.eq_of_mem_iff ((List.pairwise_lt_range).filter _) (CompletePrimes.primeList_sorted z)
  intro p
  simp [CompletePrimes.primeList_spec hz]

private theorem nonempty (i : Fin 12) : autoBins (2^(8+i.val))≠[] := by
  obtain ⟨xs,hxs⟩ := bins_suffix 2 (2^(8+i.val)) (by decide)
    (Nat.pow_le_pow_right (by decide) (by omega))
  rw [hxs]
  exact fun h => (by decide +kernel : autoBins (2^2)≠[]) (List.append_eq_nil_iff.mp h).2

theorem masterPass_of_readout (o : Ops) (tables : ℕ → Pair)
    (known : ∀ j : Fin 12, Agrees o (10920+127+512)
      (row 10920 (autoBins (2^(8+j.val)))) (tables j.val))
    (checked : readout o tables = true) : masterPass = true := by
  apply List.all_eq_true.mpr
  intro j hj
  let i : Fin 12 := ⟨j,List.mem_range.mp hj⟩
  let k := 8+j
  have h := List.all_eq_true.mp checked j hj
  have hm := masterRow_eq i
  change masterRow k masterStages = row (lastExponent k) (autoBins (2^k)) at hm
  have he : lastExponent k ≤ 10920 := by
    have all : ∀ j : Fin 12,lastExponent (8+j.val) ≤ 10920 := by decide +kernel
    exact all i
  have sh := row_eq_shift (lastExponent k) (10920-lastExponent k) (autoBins (2^k))
  rw [show lastExponent k+(10920-lastExponent k)=10920 by omega] at sh
  have exact_row := row_eq_clipped 10920 (autoBins (2^k)) (nonempty i) (tables j) (known i)
  change groupChecked k _ (masterRow k masterStages) _ = true
  rw [hm,sh,exact_row]
  exact h

end LegendreP2.FiniteSieve.Simd
