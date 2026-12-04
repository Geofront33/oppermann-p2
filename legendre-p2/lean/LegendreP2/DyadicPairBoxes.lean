module

public import LegendreP2.BlockLeastPrime

@[expose] public section

namespace LegendreP2.DyadicMass
open Finset BlockSieve DoubleMark WeightedCertificate
noncomputable section

/-- The largest credit allowed for a marked pair, with exactly the primes
up to and including its smaller prime excluded from the cofactor. -/
def pairRefund (n : ℕ) (J Y : ℝ) (r : ℕ×ℕ) : ℝ :=
  max 0 (J-Y-(score r.1+score r.2)) * raw n (r.1*r.2) (primesBelow ((r.1:ℝ)+1))

private theorem mass_nonneg (n d : ℕ) (P : Finset ℕ) : 0≤raw n d P := by
  classical
  apply sum_nonneg
  intro m _
  split_ifs
  · exact div_nonneg (le_max_left ..) (Nat.cast_nonneg _)
  · exact le_rfl

/-- Both sets of boxes may use their own real cofactor cutoff. Integer
prime divisors make every cutoff strictly above p exclude all primes ≤p. -/
theorem pairRefund_bound (n : ℕ) (J Y t c : ℝ) (r : ℕ×ℕ)
    (past : (r.1:ℝ)<t) (credit : c≤max 0 (J-Y-(score r.1+score r.2))) :
    c*raw n (r.1*r.2) (primesBelow t) ≤ pairRefund n J Y r := by
  apply le_trans (mul_le_mul_of_nonneg_right credit (mass_nonneg ..))
  apply mul_le_mul_of_nonneg_left _ (le_max_left ..)
  apply raw_antitone
  intro p hp
  obtain ⟨prime,lt⟩ := mem_primesBelow.mp hp
  have lt' : p<r.1+1 := by exact_mod_cast lt
  exact mem_primesBelow.mpr ⟨prime,(show (p:ℝ)≤r.1 by exact_mod_cast Nat.le_of_lt_succ lt').trans_lt past⟩

/-- Compare coarse and fine lower bounds only on the same physical pairs.
A fine pair may belong to a box whose two whole-bit score indices coincide. -/
theorem actual_refund_by_boxes {ι : Type*} [DecidableEq ι] {n a : ℕ} (hn : 1≤n)
    (J Y : ℝ) (boxes : Finset ι) (pairs : Finset (ℕ×ℕ)) (box : ℕ×ℕ → ι)
    (inside : ∀ r∈pairs,box r∈boxes)
    (good : ∀ r∈pairs,r.1.Prime ∧ r.2.Prime ∧ r.1<r.2 ∧ Dyadic.cutoff a≤r.1)
    (fine coarse : ι→ℝ)
    (hFine : ∀ i∈boxes,fine i≤∑ r∈pairs with box r=i,pairRefund n J Y r)
    (hCoarse : ∀ i∈boxes,coarse i≤∑ r∈pairs with box r=i,pairRefund n J Y r) :
    (∑ i∈boxes,fine i)+(∑ i∈boxes,max 0 (coarse i-fine i)) ≤
      ∑ m∈Dyadic.survivors n a,WindowMass.weight n m * refund J Y m := by
  have merged := merge_box_refunds boxes fine coarse _ hFine hCoarse
  rw [sum_fiberwise_of_maps_to inside] at merged
  refine merged.trans (actual_refund hn J Y pairs (fun r => (r.1:ℝ)+1)
    (fun r => max 0 (J-Y-(score r.1+score r.2))) ?_)
  intro r hr
  obtain ⟨hp,hq,lt,cut⟩ := good r hr
  exact ⟨hp,hq,lt,cut,by linarith,le_rfl⟩

end
end LegendreP2.DyadicMass
