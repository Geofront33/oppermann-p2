import PureMarkThin1077
import TaperedPureSupport1027

/-! The new pure score gate on short axes is paid by the shared direct bound. -/

namespace OppermannP2.TaperedPureThin1027

open Finset Real
open TentTailCount (reference logReference cutoff)
open ScoreSieveShiftedMass (triangularMean shiftWidth mean_const mean_mono)
open ScoreSievePhysical (mem_markedPrimes markWeight markWeight_bounds)
open ScoreSievePhysicalAxes (ordinarySet)
open EulerScoreLaw (law)
open LegendreP2.FullScore (Cell)
open HeadTailHighMarkRemainder (boxIndex ordinaryAxis rankAt)
open PureMarkWeightedBox1077 (capScoreBox)
open TaperedPureSupport1027 (boxes pairs pairs_read primeAxis fibre_eq)
open private pairs_odd from TaperedPureSupport1027


noncomputable section
open scoped Classical

def thinBoxes (markCap : ℕ → ℕ) (n : ℕ) (terminal : ℕ → ℤ) : Finset Cell :=
  (boxes markCap n terminal).filter (fun k => k.2 < 4)

theorem box_sum_eq {markCap : ℕ → ℕ} {n A B s : ℕ} {terminal : ℕ → ℤ}
    (lp : 0 < logReference n) (large : 3 ≤ cutoff n)
    (choices : ∀ q ∈ ordinarySet (reference n), ∃ w > 0, (terminal q,w) ∈ law q) :
    (∑ k ∈ thinBoxes markCap n terminal, capScoreBox (B-A) A (logReference n)
      (primeAxis n k.1) (ordinaryAxis n k.2) HeadTailHighMarkSupport.sign (rankAt terminal) markCap s) =
      ∑ x ∈ (pairs markCap n s terminal).filter (fun x => x.1.log2 < 4),
        -markWeight (logReference n) x.2 * HeadTailHighMarkSupport.sign x.1 *
          ScoreSieveOddTent.discrepancy (B-A) A (x.1*x.2) := by
  let T := (pairs markCap n s terminal).filter (fun x => x.1.log2 < 4)
  let f (x : Cell) :=
    -markWeight (logReference n) x.2 * HeadTailHighMarkSupport.sign x.1 *
      ScoreSieveOddTent.discrepancy (B-A) A (x.1*x.2)
  have mapTo (x : Cell) (hx : x ∈ T) : boxIndex x ∈ thinBoxes markCap n terminal := by
    obtain ⟨pair, short⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_image_of_mem boxIndex
      (TaperedPureSupport1027.pairs_sub_zero lp large pair), short⟩
  change ∑ k ∈ thinBoxes markCap n terminal, _ = ∑ x ∈ T, f x
  rw [← sum_fiberwise_of_maps_to mapTo f]
  apply sum_congr rfl
  intro k hk
  have fibre : (T.filter fun x => boxIndex x = k) =
      (pairs markCap n s terminal).filter fun x => boxIndex x = k := by
    ext x
    simp only [T, mem_filter]
    constructor
    · exact fun h => ⟨h.1.1, h.2⟩
    · rintro ⟨pair, eq⟩
      have short : x.1.log2 < 4 := by
        change (boxIndex x).2 < 4
        rw [eq]
        exact (mem_filter.mp hk).2
      exact ⟨⟨pair, short⟩, eq⟩
  rw [fibre]
  let v (a : Cell) := f a.swap
  have changeAxes :
      (∑ a ∈ (pairs markCap n s terminal).filter (fun p => boxIndex p = k), f a) =
        ∑ a ∈ ((pairs markCap n s terminal).filter (fun p => boxIndex p = k)).image Prod.swap, v a := by
    rw [sum_image Prod.swap_injective.injOn]
    rfl
  rw [changeAxes, fibre_eq lp large choices k, sum_filter, sum_product, capScoreBox]
  apply sum_congr rfl
  intro p _
  apply sum_congr rfl
  intro d _
  simp only [v,f,Prod.swap]
  rw [Nat.mul_comm d p]


theorem direct_on_ray {markCap : ℕ → ℕ} {n A B : ℕ} {terminal : ℕ → ℤ}
    (hn : 2 ≤ n) (ha : n^2 ≤ A) (wide : 2 ≤ B-A) (large : 3 ≤ cutoff n)
    (height : 200 ≤ logReference n)
    (choices : ∀ q∈ordinarySet (reference n), ∃ w>0,(terminal q,w)∈law q) :
    let L := logReference n
    let r := (halfRadius (B-A):ℝ)
    |triangularMean (shiftWidth L) (fun s => ∑ k∈thinBoxes markCap n terminal,
      capScoreBox (B-A) A L (primeAxis n k.1) (ordinaryAxis n k.2)
        HeadTailHighMarkSupport.sign (rankAt terminal) markCap s)| ≤
      (16*exp (ScoreSieveMarked.lastHeight*L))^2/(2*r) := by
  intro L r
  have lp : 0 < L := by linarith only [height]
  have read :
      (fun s => ∑ k∈thinBoxes markCap n terminal,
        capScoreBox (B-A) A L (primeAxis n k.1) (ordinaryAxis n k.2)
          HeadTailHighMarkSupport.sign (rankAt terminal) markCap s) =
      (fun s => ∑ x ∈ (pairs markCap n s terminal).filter (fun x => x.1.log2 < 4),
        -markWeight L x.2 * HeadTailHighMarkSupport.sign x.1 *
          ScoreSieveOddTent.discrepancy (B-A) A (x.1*x.2)) :=
    funext fun s => box_sum_eq (A:=A) (B:=B) (s:=s) (terminal:=terminal) lp large choices
  rw [read]
  apply PureMarkThin1077.signed_pairs_bound _ hn ha wide height
  intro s x hx
  obtain ⟨pair,short⟩ := mem_filter.mp hx
  obtain ⟨od,op⟩ := pairs_odd large pair
  have prime := (pairs_read lp large pair).2.1
  have upper := ((Nat.log2_eq_iff od.pos.ne').mp (rfl : x.1.log2=x.1.log2)).2.le
  have power : (2:ℕ)^(x.1.log2+1) ≤ 16 := Nat.pow_le_pow_right (by decide)
    (by omega : x.1.log2+1 ≤ 4)
  exact ⟨od,op,by exact_mod_cast upper.trans power,prime⟩

#print axioms direct_on_ray

end
end OppermannP2.TaperedPureThin1027
