import SmoothReciprocalEnergy
import OppermannP2.Analytic.HeadTail.HeadTailDiagonalAudit
import Batteries.Tactic.OpenPrivate

/-! An area-first dyadic sum. Increasing prices are charged by one upper
mesh sum and a single integer endpoint, even if every band is thin. -/

namespace OppermannP2.MonotoneAreaSum

open Finset Real
open PrefixCrossedMomentsAudit (dyad G)
open private dyad_pos G_pos from OppermannP2.Analytic.HeadTail.PrefixCrossedMomentsAudit
open private geometric_from_top from OppermannP2.Analytic.HeadTail.HeadTailDiagonalAudit
open scoped Classical

noncomputable section

private theorem card_interval_le (S : Finset ℕ) {a b : ℝ} (ab : a ≤ b)
    (mem : ∀ j ∈ S, a ≤ (j:ℝ) ∧ (j:ℝ) ≤ b) : (S.card:ℝ) ≤ b-a+1 := by
  by_cases h : S.Nonempty
  · let lo := S.min' h
    let hi := S.max' h
    have loHi := S.min'_le hi (S.max'_mem h)
    have sub : S ⊆ Icc lo hi := fun j hj => mem_Icc.mpr ⟨S.min'_le j hj,S.le_max' j hj⟩
    have card := card_le_card sub
    rw [Nat.card_Icc] at card
    have cardR : (S.card:ℝ) ≤ ((hi+1-lo:ℕ):ℝ) := by exact_mod_cast card
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one] at cardR
    linarith only [cardR, (mem lo (S.min'_mem h)).1, (mem hi (S.max'_mem h)).2]
  · rw [Finset.not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero]
    linarith only [ab]

def bucket (top step : ℝ) (bins j : ℕ) : ℕ :=
  min ⌊(top-(j:ℝ))/step⌋₊ (bins-1)

theorem bucket_upper {top step : ℝ} {bins j : ℕ} (wp : 0 < step) (upper : (j:ℝ) ≤ top) :
    (j:ℝ) ≤ top-(bucket top step bins j:ℝ)*step := by
  have floor := Nat.floor_le (div_nonneg (sub_nonneg.mpr upper) wp.le)
  have part : (bucket top step bins j:ℝ) ≤ ⌊(top-(j:ℝ))/step⌋₊ := by
    exact_mod_cast (min_le_left ⌊(top-(j:ℝ))/step⌋₊ (bins-1))
  have bound := (le_div_iff₀ wp).mp (part.trans floor)
  linarith only [bound]

theorem sum_mesh (S : Finset ℕ) {top step : ℝ} {bins : ℕ} (wp : 0 < step) (bp : 0 < bins)
    (support : ∀ j ∈ S, top-(bins:ℝ)*step ≤ (j:ℝ) ∧ (j:ℝ) ≤ top)
    (price : ℕ → ℝ) (nn : 0 ≤ price) (anti : AntitoneOn price (Set.Iio bins)) :
    (∑ j ∈ S, price (bucket top step bins j)) ≤
      step*(∑ i ∈ range bins,price i)+price 0 := by
  let scale := (bins:ℝ)*step
  have binsP : 0 < (bins:ℝ) := by exact_mod_cast bp
  have scaleP : 0 < scale := mul_pos binsP wp
  let index := bucket top step bins
  have inside (j : ℕ) (hj : j ∈ S) : index j < bins := (min_le_right ..).trans_lt (by omega)
  have below (k : ℕ) (hk : k ≤ bins) :
      (∑ j ∈ S.filter (fun j => index j < k), (1/scale:ℝ)) ≤ (k:ℝ)/bins+1/scale := by
    let T := S.filter (fun j => index j < k)
    have range (j : ℕ) (hj : j ∈ T) : top-(k:ℝ)*step ≤ (j:ℝ) ∧ (j:ℝ) ≤ top := by
      obtain ⟨mem, bin⟩ := mem_filter.mp hj
      have topbound := (support j mem).2
      refine ⟨?_,topbound⟩
      by_cases all : k = bins
      · subst k
        exact (support j mem).1
      · have lt := lt_of_le_of_ne hk all
        have below : ⌊(top-(j:ℝ))/step⌋₊ < k := by
          dsimp [index,bucket] at bin
          omega
        have bound := (div_lt_iff₀ wp).1
          ((Nat.floor_lt (div_nonneg (sub_nonneg.mpr topbound) wp.le)).mp below)
        linarith only [bound]
    have endpoints : top-(k:ℝ)*step ≤ top := sub_le_self _ (by positivity)
    have cnt := card_interval_le T endpoints range
    change (∑ _ ∈ T,(1/scale:ℝ)) ≤ _
    rw [sum_const,nsmul_eq_mul,mul_one_div]
    refine (div_le_div_of_nonneg_right cnt scaleP.le).trans_eq ?_
    dsimp [scale]
    field_simp
    ring
  have main := SmoothReciprocalEnergy.binned_mass_bound bp index (fun _ => 1/scale)
    price inside below nn anti
  have left : (∑ j ∈ S,1/scale*price (index j)) = (∑ j ∈ S,price (index j))/scale := by
    rw [sum_div]
    apply sum_congr rfl
    intro i _
    ring
  rw [left] at main
  apply (div_le_iff₀ scaleP).1 at main
  convert main using 1
  dsimp [scale]
  field_simp

theorem sum_weighted_area_image (T : Finset (ℕ×ℕ)) {long : ℝ}
    (support : ∀ k ∈ T, (k.1:ℝ) ≤ long) (price : ℕ → ℝ) (nn : 0 ≤ price) :
    (∑ k ∈ T,dyad ((k.1:ℝ)/2)*price (k.1+k.2)) ≤
      G (1/2)*dyad (long/2)*(∑ a ∈ T.image (fun k => k.1+k.2),price a) := by
  let area (k : ℕ×ℕ) := k.1+k.2
  let A := T.image area
  have fibre (a : ℕ) :
      (∑ k ∈ T.filter (fun k => area k=a), dyad ((k.1:ℝ)/2)) ≤ G (1/2)*dyad (long/2) := by
    let F := T.filter (fun k => area k=a)
    have inj : Set.InjOn (Prod.fst : ℕ×ℕ → ℕ) F := by
      intro x hx y hy same
      have hxA : x.1+x.2=a := (mem_filter.mp hx).2
      have hyA : y.1+y.2=a := (mem_filter.mp hy).2
      exact Prod.ext same (by omega)
    have each (j : ℕ) (hj : j ∈ F.image Prod.fst) : (1/2:ℝ)*(j:ℝ)+0 ≤ long/2 := by
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
      linarith only [support k (mem_filter.mp hk).1]
    have main := geometric_from_top (F.image Prod.fst) (by norm_num : (0:ℝ)<1/2) each
    rw [sum_image inj] at main
    have same (k : ℕ×ℕ) : (1/2:ℝ)*k.1+0=(k.1:ℝ)/2 := by ring
    simpa only [F,same] using main
  rw [← sum_fiberwise_of_maps_to (t:=A) (fun k hk => mem_image_of_mem area hk)]
  rw [mul_sum]
  apply sum_le_sum
  intro a _
  have clean : (∑ k ∈ T.filter (fun k => area k=a),dyad ((k.1:ℝ)/2)*price (k.1+k.2)) =
      (∑ k ∈ T.filter (fun k => area k=a),dyad ((k.1:ℝ)/2))*price a := by
    rw [sum_mul]
    exact sum_congr rfl (fun k hk => by
      have ex : k.1+k.2=a := (mem_filter.mp hk).2
      rw [ex])
  rw [clean]
  exact mul_le_mul_of_nonneg_right (fibre a) (nn _)

theorem sum_weighted_area (T : Finset (ℕ×ℕ)) {long top step : ℝ} {bins : ℕ}
    (wp : 0 < step) (bp : 0 < bins)
    (support : ∀ k ∈ T, (k.1:ℝ) ≤ long ∧
      top-(bins:ℝ)*step ≤ ((k.1+k.2:ℕ):ℝ) ∧ ((k.1+k.2:ℕ):ℝ) ≤ top)
    (price : ℕ → ℝ) (nn : 0 ≤ price) (anti : AntitoneOn price (Set.Iio bins)) :
    (∑ k ∈ T,dyad ((k.1:ℝ)/2)*price (bucket top step bins (k.1+k.2))) ≤
      G (1/2)*dyad (long/2)*(step*(∑ i ∈ range bins,price i)+price 0) := by
  have memA (a : ℕ) (ha : a ∈ T.image (fun k => k.1+k.2)) :
      top-(bins:ℝ)*step ≤ (a:ℝ) ∧ (a:ℝ) ≤ top := by
    obtain ⟨k,hk,rfl⟩ := mem_image.mp ha
    exact (support k hk).2
  exact (sum_weighted_area_image T (fun k hk => (support k hk).1)
    (fun a => price (bucket top step bins a)) (fun a => nn (bucket top step bins a))).trans
    (mul_le_mul_of_nonneg_left (sum_mesh _ wp bp memA price nn anti)
      (mul_nonneg (G_pos (by norm_num)).le (dyad_pos _).le))

#print axioms sum_mesh
#print axioms sum_weighted_area_image
#print axioms sum_weighted_area

end
end OppermannP2.MonotoneAreaSum
