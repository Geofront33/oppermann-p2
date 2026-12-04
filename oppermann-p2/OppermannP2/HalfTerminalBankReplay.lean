import OppermannP2.HalfTerminalQuadraticBankFees

/-! Sum the checked reciprocal bank in one pass for a row with supplied fees. -/

namespace OppermannP2.HalfTerminalQuadratic

open Finset LegendreP2 LegendreP2.FiniteSieve
open Elementary (up)
open Greaves.Bank (span)

set_option maxRecDepth 80000
set_option maxHeartbeats 3000000
set_option Elab.async false

private theorem span_mass_cons (k : ℕ) (head : ReciprocalBin) (tail : List ReciprocalBin) :
    (span k (k+1) (head::tail)).2 =
      (span k (k+1) tail).2 + if k=head.score then head.mass else 0 := by
  change (let (c,v) := span k (k+1) tail
    if k ≤ head.score ∧ head.score < k+1 then (c+head.count,v+head.mass) else (c,v)).2 = _
  cases span k (k+1) tail with
  | mk c v =>
    by_cases same : k=head.score
    · subst k
      simp
    · have outside : ¬ (k ≤ head.score ∧ head.score < k+1) := by omega
      simp only [outside,same,ite_false,Nat.add_zero]

private theorem span_mass_absent {k : ℕ} {bins : List ReciprocalBin}
    (absent : k ∉ bins.map ReciprocalBin.score) : (span k (k+1) bins).2 = 0 := by
  induction bins with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at absent
    simp [span_mass_cons,absent.1,ih absent.2]

private def bankFee (low high : ℕ) (charge : ℕ → ℕ → ℕ) (bin : ReciprocalBin) : ℕ :=
  if low ≤ bin.score ∧ bin.score < high then charge bin.score bin.mass else 0

private theorem sum_bank (low high : ℕ) (charge : ℕ → ℕ → ℕ) (zero : ∀ k, charge k 0=0)
    (bins : List ReciprocalBin)
    (unique : (bins.map ReciprocalBin.score).Nodup) :
    (∑ k ∈ Ico low high, charge k (span k (k+1) bins).2) = (bins.map (bankFee low high charge)).sum := by
  induction bins with
  | nil => simp only [span,zero,sum_const_zero,List.map_nil,List.sum_nil]
  | cons b bs ih =>
    simp only [List.map_cons,List.nodup_cons] at unique
    have point (k : ℕ) : charge k (span k (k+1) (b::bs)).2 =
        charge k (span k (k+1) bs).2 + if k=b.score then charge k b.mass else 0 := by
      rw [span_mass_cons]
      by_cases same : k=b.score
      · subst k
        simp only [span_mass_absent unique.1,ite_true,Nat.zero_add,zero]
      · simp only [same,ite_false,Nat.add_zero]
    have diagonal : (∑ k ∈ Ico low high, if k=b.score then charge k b.mass else 0) =
        bankFee low high charge b := by
      simp only [Finset.sum_ite_eq',Finset.mem_Ico,bankFee]
    rw [sum_congr rfl (fun k _ => point k),sum_add_distrib,ih unique.2,diagonal,
      List.map_cons,List.sum_cons,Nat.add_comm]

private theorem reciprocal_scores_unique :
    (SimdReciprocal.allBins.map ReciprocalBin.score).Nodup := by
  have sorted : (SimdReciprocal.allBins.map ReciprocalBin.score).IsChain (·<·) := by decide +kernel
  exact (List.isChain_iff_pairwise.mp sorted).imp (fun h => Nat.ne_of_lt h)

def lowWordFromBank (fee : ℕ → ℕ) : ℕ :=
  (SimdReciprocal.allBins.map (bankFee 1600 2816 fun k mass => up (fee k*mass) (2^70))).sum

theorem lowWord_eq_bank (fee : ℕ → ℕ) : lowWord fee = lowWordFromBank fee := by
  let word := fun k => up (fee k*(span k (k+1) SimdReciprocal.allBins).2) (2^70)
  calc
    lowWord fee = ∑ i ∈ range (2816-1600), word (1600+i) := rfl
    _ = ∑ k ∈ Ico 1600 2816, word k := by symm; rw [Finset.sum_Ico_eq_sum_range]
    _ = lowWordFromBank fee := sum_bank 1600 2816 (fun k mass => up (fee k*mass) (2^70))
      (fun k => by rw [Nat.mul_zero]; rfl) SimdReciprocal.allBins reciprocal_scores_unique

#print axioms lowWord_eq_bank

end OppermannP2.HalfTerminalQuadratic
