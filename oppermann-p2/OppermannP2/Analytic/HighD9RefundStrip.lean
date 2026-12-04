import OppermannP2.FineD9Pairs
import OppermannP2.DyadicBandNoPairs

/-! A strip of disjoint full-bit pair boxes at the first high-prime cutoff. -/

namespace OppermannP2.HighD9NoPsi

open Finset FineD9 DyadicBandNoPairs
open HalfTable (Table Bounds scale quarterPrefix halfTableVolume)
open LegendreP2.DyadicPrimeMass (Theta4)

def stripRight (i : ℕ) : ℕ := 5760+16*i

noncomputable def stripPairs (count : ℕ) : Finset (ℕ×ℕ) :=
  (range count).biUnion (fun i => rangePairs 16 5744 (stripRight i))

def stripWord (table : Table) (s j count : ℕ) : ℕ :=
  ∑ i∈range count, rangePairCreditWord table 16 s Z j Y 5744 (stripRight i)

private theorem strip_disjoint (count : ℕ) :
    Set.PairwiseDisjoint (↑(range count) : Set ℕ) (fun i => rangePairs 16 5744 (stripRight i)) := by
  intro i _ j _ different
  apply disjoint_left.mpr
  intro r ri rj
  have right (k : ℕ) (inside : r∈rangePairs 16 5744 (stripRight k)) :
      FinePrimeMass.boundary (stripRight k) ≤ (r.2:ℝ) ∧
        (r.2:ℝ) < FinePrimeMass.boundary (stripRight k+16) := by
    have b := (mem_product.mp (mem_filter.mp inside).1).2
    exact ((FinePrimeMass.mem_block (by unfold stripRight; omega) (Nat.le_add_right ..)).mp b).2
  obtain ⟨loI,hiI⟩ := right i ri
  obtain ⟨loJ,hiJ⟩ := right j rj
  rcases lt_or_gt_of_ne different with first | second
  · have order : stripRight i+16 ≤ stripRight j := by unfold stripRight; omega
    exact (hiI.trans_le (boundary_mono order)).not_ge loJ
  · have order : stripRight j+16 ≤ stripRight i := by unfold stripRight; omega
    exact (hiJ.trans_le (boundary_mono order)).not_ge loI

theorem strip_good {count : ℕ} {r : ℕ×ℕ} (member : r∈stripPairs count) :
    r.1.Prime ∧ r.2.Prime ∧ r.1 < r.2 ∧ LegendreP2.DyadicPrimeMass.boundary Z ≤ (r.1:ℝ) := by
  obtain ⟨i,_,room⟩ := mem_biUnion.mp member
  obtain ⟨raw,sorted⟩ := mem_filter.mp room
  obtain ⟨p,q⟩ := mem_product.mp raw
  have a := (FinePrimeMass.mem_block (by decide : 16<5744) (by decide : 5744≤5744+16)).mp p
  have b := (FinePrimeMass.mem_block (show 16<stripRight i by unfold stripRight; omega)
    (Nat.le_add_right ..)).mp q
  refine ⟨a.1,b.1,sorted,?_⟩
  rw [← FineD9.boundary_quarter]
  exact a.2.1

theorem strip_sound (theta : Theta4) (ratio : QuarterVolumeRatio) {n A s j count : ℕ} {table : Table}
    (hn : 2≤n) (start : s≤168) (fits : count≤256) (ordered : Y≤j)
    (checked : Bounds s n A DyadicBandNoPairs.width (quarterPrefix 1440) table) :
    (stripWord table s j count:ℝ)*Y*halfTableVolume n Z ≤
      (scale:ℝ)*∑ r∈stripPairs count,SieveMass.pairRefundMass n A j Y r := by
  unfold stripWord stripPairs
  rw [Nat.cast_sum,sum_mul,sum_mul,sum_biUnion (strip_disjoint count),mul_sum]
  apply sum_le_sum
  intro i member
  have within := mem_range.mp member
  refine rangePairCreditWord_sound_of_ratio (d:=16) (a:=5744) (b:=stripRight i)
    theta ratio hn (by decide) (by decide) (by decide)
    (by decide) (Or.inr (by unfold stripRight; omega)) (by decide) ordered ?_ checked
  unfold rangePairAddress stripRight DyadicBandNoPairs.width
  omega

#print axioms strip_good
#print axioms strip_sound

end OppermannP2.HighD9NoPsi
