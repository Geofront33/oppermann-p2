import OppermannP2.Analytic.ScoreSieveBoxBudget
import OppermannP2.Analytic.ScoreSieveDyadicBudgetNormalize

/-! Partition the support of a signed physical sum into occupied dyadic boxes. -/

namespace OppermannP2.ScoreSieveDyadicBudget

open Finset Real LegendreP2.FullScore
open scoped Classical

noncomputable section

def oddAxis (j : ℕ) : Finset ℕ := (Ico (2^j) (2*(2^j))).filter Odd

theorem mem_oddAxis {m j : ℕ} : m ∈ oddAxis j ↔ m.log2 = j ∧ Odd m := by
  constructor
  · intro h
    obtain ⟨mem,odd⟩ := mem_filter.mp h
    obtain ⟨lo,hi⟩ := mem_Ico.mp mem
    have pos : 0 < m := (by positivity : 0 < (2:ℕ)^j).trans_le lo
    exact ⟨(Nat.log2_eq_iff pos.ne').mpr ⟨lo,by simpa only [pow_succ,Nat.mul_comm] using hi⟩,odd⟩
  · rintro ⟨hj,odd⟩
    have zero : m ≠ 0 := fun h => by simp [h] at odd
    have ⟨lo,hi⟩ := (Nat.log2_eq_iff zero).mp hj
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨lo,by simpa only [pow_succ,Nat.mul_comm] using hi⟩,odd⟩

def dyadicIndex (p : Cell) : Cell := (p.1.log2,p.2.log2)

def occupied (pairs : Finset Cell) : Finset Cell := pairs.image dyadicIndex

theorem odd_fibres (pairs : Finset Cell) (odd : ∀ p ∈ pairs, Odd p.1 ∧ Odd p.2)
    (f : ℕ → ℕ → ℝ) :
    (∑ p ∈ pairs, f p.1 p.2) = ∑ k ∈ occupied pairs,
      ∑ m ∈ oddAxis k.1, ∑ c ∈ oddAxis k.2, if (m,c) ∈ pairs then f m c else 0 := by
  change _ = ∑ k ∈ pairs.image dyadicIndex, _
  rw [← sum_fiberwise_of_maps_to (fun _ h => mem_image_of_mem dyadicIndex h) (fun p : Cell => f p.1 p.2)]
  apply sum_congr rfl
  intro k _
  have fibre : (pairs.filter (fun p => dyadicIndex p = k)) =
      ((oddAxis k.1) ×ˢ (oddAxis k.2)).filter (· ∈ pairs) := by
    ext p
    simp only [mem_filter,mem_product,mem_oddAxis]
    constructor
    · rintro ⟨hp,eq⟩
      exact ⟨⟨⟨congrArg Prod.fst eq,(odd p hp).1⟩,⟨congrArg Prod.snd eq,(odd p hp).2⟩⟩,hp⟩
    · rintro ⟨⟨⟨hm,_⟩,⟨hc,_⟩⟩,hp⟩
      exact ⟨hp,Prod.ext hm hc⟩
  rw [fibre,sum_filter,sum_product]

theorem occupied_footprint {X : ℝ} {pairs : Finset Cell}
    (localFootprint : ∀ p ∈ pairs, Footprint X {dyadicIndex p}) : Footprint X (occupied pairs) := by
  have witness k (hk : k ∈ occupied pairs) : Footprint X {k} := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hk
    exact localFootprint p hp
  exact ⟨fun k hk => (witness k hk).total k (mem_singleton_self k),
    fun k hk => (witness k hk).rowCap k (mem_singleton_self k),
    fun k hk => (witness k hk).columnCap k (mem_singleton_self k),
    fun k hk => (witness k hk).rowArea k (mem_singleton_self k),
    fun k hk => (witness k hk).columnArea k (mem_singleton_self k)⟩

theorem raw_of_box_sums {X radius E : ℝ} (xp : 0 < X) (hL : 1430 ≤ log X)
    (hr : 0.4851 * sqrt X ≤ radius) {crossed below tiny : Finset Cell}
    (gcross : Footprint X crossed) (gbelow : Footprint X below) (gtiny : Footprint X tiny)
    (hcross : ∀ k ∈ crossed, X ^ physicalAlpha / 2 ≤ LegendreP2.FullScore.row k)
    (htcross : ∀ k ∈ tiny, X ^ physicalAlpha / 2 ≤ LegendreP2.FullScore.row k)
    (hsmall : ∀ k ∈ tiny, min (LegendreP2.FullScore.row k) (LegendreP2.FullScore.col k) < X ^ (0.02 : ℝ))
    (F G T : Cell → ℝ)
    (eq : E = (∑ k ∈ crossed, F k) + (∑ k ∈ below, G k) + (∑ k ∈ tiny, T k))
    (crossCharge : ∀ k ∈ crossed, |F k| ≤
      ScoreSieveSpatialBudget.crossed (ScoreSieveSpatialBudget.comparison (log X)) *
        (unfoldedPrice X radius k + foldedPrice X radius k))
    (belowCharge : ∀ k ∈ below, |G k| ≤
      ScoreSieveSpatialBudget.below (ScoreSieveSpatialBudget.comparison (log X)) * unfoldedPrice X radius k)
    (tinyCharge : ∀ k ∈ tiny, |T k| ≤ 2*area k) : |E| ≤ rawTaperedEnvelope X := by
  refine raw_of_dyadic_prices xp hL hr gcross gbelow gtiny hcross htcross hsmall ?_
  rw [eq,mul_sum,mul_sum]
  refine (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add ?_ ?_)) ?_)
  · exact (abs_sum_le_sum_abs ..).trans (sum_le_sum crossCharge)
  · exact (abs_sum_le_sum_abs ..).trans (sum_le_sum belowCharge)
  · exact (abs_sum_le_sum_abs ..).trans (sum_le_sum tinyCharge)

#print axioms odd_fibres
#print axioms occupied_footprint
#print axioms raw_of_box_sums

end
end OppermannP2.ScoreSieveDyadicBudget
