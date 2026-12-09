import ShiftedFoldGeometry
import ShiftedFoldMoments

/-! The positive fold moment gains one half-power from the live
divisor's inverse-power tail. This cancels the remaining half-power
growth of a short bin after the area bound. -/

namespace OppermannP2.ShiftedFoldBinMoments

open Finset Real TentTailCount
open ScoreSievePhysicalAxes (ordinarySet)
open ScoreSieveDyadicBudget (gross wheel_three_halves)
open ScoreSieveCoprime (dividedAxis mem_dividedAxis)
open EulerScoreLaw (law delta)
open TailHeight (height2 height2_log)
open LegendreP2.FullScore (Cell)
open OccupiedSupport (boxesAt)
open ShiftedActualProjection (longCoordinatesAt)
open ShiftedFoldMoments (positive_large_tail)
open ShiftedFoldGeometry (binEdge long_divisor_ge_bin_edge)
open PrefixCrossedMomentsAudit (dyad G)
open HeadTailWindowMoment (mixed_from_short)
open private dyad_pos G_pos from OppermannP2.Analytic.HeadTail.PrefixCrossedMomentsAudit
open private geometric_from_top from OppermannP2.Analytic.HeadTail.HeadTailDiagonalAudit
open scoped Classical

noncomputable section

private theorem edge4 {n j : ℕ} (height : 220 ≤ logReference n)
    (above : (31/250:ℝ)*height2 n < (j:ℝ)) : 4 ≤ binEdge n 0.4444 j := by
  have edge := mul_lt_mul_of_pos_right above (log_pos (by norm_num : (1:ℝ)<2))
  rw [mul_assoc,height2_log] at edge
  unfold binEdge
  norm_num [gross,delta] at edge ⊢
  linarith only [edge,height]

private def profile (mass : ℝ) (n j : ℕ) : ℝ :=
  if (j:ℝ) ≤ (31/250:ℝ)*height2 n then mass else 3*exp (-binEdge n 0.4444 j/2)

private theorem profile_nonneg {mass : ℝ} (nonneg : 0 ≤ mass) (n j : ℕ) : 0 ≤ profile mass n j := by
  unfold profile
  split
  · exact nonneg
  · positivity

private theorem cancels (n j : ℕ) :
    (3*exp (-binEdge n 0.4444 j/2))*dyad ((1/2:ℝ)*j) =
      (3*exp (delta/2))*dyad (0.0528*height2 n) := by
  have ex : -binEdge n 0.4444 j/2+log 2*((1/2:ℝ)*j) =
      delta/2+log 2*(0.0528*height2 n) := by
    rw [binEdge,←height2_log]
    norm_num [gross]
    ring
  unfold dyad
  rw [rpow_def_of_pos (by norm_num : (0:ℝ)<2),rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
  rw [mul_assoc,←exp_add,ex,exp_add]
  ring

private theorem card_between {I : Finset ℕ} {lo hi : ℝ} (lo0 : 0 ≤ lo)
    (lt : ∀ j∈I,lo < (j:ℝ)) (le : ∀ j∈I,(j:ℝ) ≤ hi) :
    (I.card:ℝ) ≤ max 0 (hi-lo+1) := by
  let loN := ⌊lo⌋₊
  let hiN := ⌊hi⌋₊
  have sub : I⊆Ico (loN+1) (hiN+1) := by
    intro j hj
    apply mem_Ico.mpr
    refine ⟨?_,Nat.lt_succ_of_le (Nat.le_floor (le j hj))⟩
    have jlt := (Nat.floor_le lo0).trans_lt (lt j hj)
    exact Nat.succ_le_of_lt (by exact_mod_cast jlt)
  by_cases some : I.Nonempty
  · obtain ⟨j,hj⟩ := some
    have hi0 := (Nat.cast_nonneg j).trans (le j hj)
    have flo : loN ≤ hiN := Nat.floor_mono ((lt j hj).le.trans (le j hj))
    have numeric := card_le_card sub
    rw [Nat.card_Ico,show hiN+1-(loN+1)=hiN-loN by omega] at numeric
    have caster : (I.card:ℝ) ≤ (hiN:ℝ)-loN := by
      have raw : (I.card:ℝ) ≤ ((hiN-loN:ℕ):ℝ) := by exact_mod_cast numeric
      rwa [Nat.cast_sub flo] at raw
    have less : (hiN:ℝ)-loN ≤ hi-lo+1 := by
      linarith only [Nat.floor_le hi0,Nat.lt_floor_add_one lo]
    exact caster.trans (less.trans (le_max_right _ _))
  · simp only [not_nonempty_iff_eq_empty.mp some,card_empty,Nat.cast_zero]
    exact le_max_left _ _

def profileAt (mass t b u : ℝ) (n j : ℕ) : ℝ :=
  if (j:ℝ) ≤ u*height2 n then mass else t*exp (-binEdge n b j/2)

theorem profileAt_nonneg {mass t b u : ℝ} (hm : 0 ≤ mass) (ht : 0 ≤ t)
    (n j : ℕ) : 0 ≤ profileAt mass t b u n j := by
  unfold profileAt
  split
  · exact hm
  · positivity

private theorem cancels_at (t b : ℝ) (n j : ℕ) :
    (t*exp (-binEdge n b j/2))*dyad ((1/2:ℝ)*j) =
      (t*exp (delta/2))*dyad ((gross-b)*height2 n/2) := by
  have ex : -binEdge n b j/2+log 2*((1/2:ℝ)*j) =
      delta/2+log 2*((gross-b)*height2 n/2) := by
    rw [binEdge,←height2_log]
    ring
  unfold dyad
  rw [rpow_def_of_pos (by norm_num : (0:ℝ)<2),rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
  rw [mul_assoc,←exp_add,ex,exp_add]
  ring

/-- Geometric sums above an arbitrary short-bin cutoff are paid by the
live divisor's inverse half-power, leaving only a count of those bins. -/
theorem short_profile_at {n : ℕ} {mass t b u v : ℝ} (hm : 0 ≤ mass) (ht : 0 ≤ t)
    (hn : 0 ≤ height2 n) (hu : 0 ≤ u) (I : Finset ℕ)
    (cap : ∀ j∈I,(j:ℝ) ≤ v*height2 n) :
    (∑ j∈I,profileAt mass t b u n j*dyad ((1/2:ℝ)*j)) ≤
      mass*G (1/2)*dyad (u*height2 n/2) +
        (t*exp (delta/2))*dyad ((gross-b)*height2 n/2)*
          max 0 ((v-u)*height2 n+1) := by
  let small := fun j : ℕ => (j:ℝ) ≤ u*height2 n
  have lo : (∑ j∈I.filter small,profileAt mass t b u n j*dyad ((1/2:ℝ)*j)) ≤
      mass*G (1/2)*dyad (u*height2 n/2) := by
    have geo := geometric_from_top (I.filter small) (c:=0) (t:=1/2)
      (v:=u*height2 n/2) (by norm_num) (fun j hj => by
        have jl := (mem_filter.mp hj).2
        change (j:ℝ) ≤ u*height2 n at jl
        linarith only [jl])
    calc
      _ = ∑ j∈I.filter small,mass*dyad ((1/2:ℝ)*j+0) :=
        sum_congr rfl (fun j hj => by rw [profileAt,ite_eq_left (mem_filter.mp hj).2,add_zero])
      _ = mass*(∑ j∈I.filter small,dyad ((1/2:ℝ)*j+0)) := by rw [mul_sum]
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left geo hm
  let W := (t*exp (delta/2))*dyad ((gross-b)*height2 n/2)
  have hi : (∑ j∈I.filter (fun j => ¬small j),profileAt mass t b u n j*dyad ((1/2:ℝ)*j)) ≤
      W*max 0 ((v-u)*height2 n+1) := by
    have size := card_between (I:=I.filter (fun j => ¬small j))
      (lo:=u*height2 n) (hi:=v*height2 n) (mul_nonneg hu hn)
      (fun j hj => lt_of_not_ge (mem_filter.mp hj).2) (fun j hj => cap j (mem_filter.mp hj).1)
    rw [show v*height2 n-u*height2 n+1 = (v-u)*height2 n+1 by ring] at size
    calc
      _ = ∑ _j ∈ I.filter (fun j => ¬small j),W := by
        apply sum_congr rfl
        intro j hj
        rw [profileAt,ite_eq_right (mem_filter.mp hj).2]
        exact cancels_at t b n j
      _ = W*((I.filter fun j => ¬small j).card:ℝ) := by simp [mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left size
        (mul_nonneg (mul_nonneg ht (exp_pos _).le) (dyad_pos _).le)
  rw [←sum_filter_add_sum_filter_not I small]
  exact add_le_add lo hi

private theorem short_profile {n : ℕ} {mass : ℝ} (massNonneg : 0 ≤ mass)
    (hn : 0 ≤ height2 n) (I : Finset ℕ)
    (cap : ∀ j∈I,(j:ℝ) ≤ 0.1584*height2 n) :
    (∑ j∈I,profile mass n j*dyad ((1/2:ℝ)*j)) ≤
      mass*G (1/2)*dyad (0.062*height2 n) +
        (3*exp (delta/2))*dyad (0.0528*height2 n)*(0.0344*height2 n+1) := by
  let small := fun j : ℕ => (j:ℝ) ≤ (31/250:ℝ)*height2 n
  have lo : (∑ j∈I.filter small,profile mass n j*dyad ((1/2:ℝ)*j)) ≤
      mass*G (1/2)*dyad (0.062*height2 n) := by
    have geo := geometric_from_top (I.filter small) (c:=0) (t:=1/2) (v:=0.062*height2 n) (by norm_num)
      (fun j hj => by
        have jl := (mem_filter.mp hj).2
        change (j:ℝ) ≤ (31/250:ℝ)*height2 n at jl
        linarith only [jl])
    calc
      _ = ∑ j∈I.filter small,mass*dyad ((1/2:ℝ)*j+0) :=
        sum_congr rfl (fun j hj => by rw [profile,ite_eq_left (mem_filter.mp hj).2,add_zero])
      _ = mass*(∑ j∈I.filter small,dyad ((1/2:ℝ)*j+0)) := by rw [mul_sum]
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left geo massNonneg
  have hi : (∑ j∈I.filter (fun j => ¬small j),profile mass n j*dyad ((1/2:ℝ)*j)) ≤
      (3*exp (delta/2))*dyad (0.0528*height2 n)*(0.0344*height2 n+1) := by
    have size := card_between (I:=I.filter (fun j => ¬small j))
      (lo:=((31/250:ℝ)*height2 n)) (hi:=0.1584*height2 n) (by positivity)
      (fun j hj => lt_of_not_ge (mem_filter.mp hj).2) (fun j hj => cap j (mem_filter.mp hj).1)
    have diff : 0.1584*height2 n-((31/250:ℝ)*height2 n)+1 = 0.0344*height2 n+1 := by ring
    rw [diff,max_eq_right (by positivity)] at size
    let W := (3*exp (delta/2))*dyad (0.0528*height2 n)
    calc
      _ = ∑ _j ∈ I.filter (fun j => ¬small j),W := by
        apply sum_congr rfl
        intro j hj
        rw [profile,ite_eq_right (mem_filter.mp hj).2]
        exact cancels n j
      _ = W*((I.filter fun j => ¬small j).card:ℝ) := by simp [mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left size (mul_nonneg (by positivity) (dyad_pos _).le)
  rw [←sum_filter_add_sum_filter_not I small]
  exact add_le_add lo hi

/-- Below the ordinary cutoff the wheel pays one untruncated geometric
moment. Above it the divisor tail cancels the short-axis half-power at
each bin, leaving just the number of short bins. -/
theorem positive_sum_by_bins_of_mass {n : ℕ} {terminal : ℕ → ℤ} {mass : ℝ}
    (height : 220 ≤ logReference n)
    (choices : ∀ q ∈ ordinarySet (reference n), ∃ w > 0, (terminal q,w) ∈ law q)
    (T : Finset Cell) (E : Cell → Finset ℕ) (inside : T⊆boxesAt n 0 0.4444 terminal)
    (large : ∀ k∈T,∀ e∈E k,3998 ≤ e)
    (live : ∀ k∈T,∀ e∈E k,(dividedAxis (longCoordinatesAt n 0.4444 terminal k) e).Nonempty)
    {rho : ℕ → Cell → ℝ} (unit : ∀ k∈T,∀ e∈E k,rho e k ≤ 1)
    (massNonneg : 0 ≤ mass)
    (massBound : ∀ k∈T, (∑ e∈E k,(e:ℝ)^(-(3/2):ℝ)) ≤ mass) :
    (∑ k∈T,∑ e∈E k,(e:ℝ)^(-(3/2):ℝ)*(rho e k*dyad ((1/2:ℝ)*k.1+k.2))) ≤
      dyad (0.275*height2 n)*G (1/2)*
        (mass*G (1/2)*dyad (0.062*height2 n)+
          (3*exp (delta/2))*dyad (0.0528*height2 n)*(0.0344*height2 n+1)) := by
  let H : ℝ := height2 n
  have h0 : 0 ≤ H := div_nonneg (by linarith only [height]) (log_nonneg (by norm_num))
  have h1 : 1 ≤ logReference n := (by norm_num : (1:ℝ) ≤ 220).trans height
  have area (k : Cell) (hk : k∈T) : (k.1:ℝ)+k.2 ≤ 0.55*H :=
    (OccupiedBoxGeometry.box_bounds_at h1 (by norm_num) choices (inside hk)).2.2
  have cap (j : ℕ) (hj : j∈T.image Prod.snd) : (j:ℝ) ≤ 0.1584*H := by
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
    simpa only [show 3*((0.55:ℝ)-0.4444)/2 = 0.1584 by norm_num] using
      (OccupiedBoxGeometry.box_bounds_at h1 (by norm_num) choices (inside hk)).2.1
  let density (k : Cell) : ℝ := ∑ e∈E k,(e:ℝ)^(-(3/2):ℝ)*rho e k
  have dom (k : Cell) (hk : k∈T) : density k ≤ profile mass n k.2 := by
    have base : density k ≤ ∑ e∈E k,(e:ℝ)^(-(3/2):ℝ) := by
      apply sum_le_sum
      intro e he
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (unit k hk e he) (rpow_nonneg (Nat.cast_nonneg _) _)
    unfold profile
    split
    · exact base.trans (massBound k hk)
    · rename_i above
      have top : (31/250:ℝ)*H < (k.2:ℝ) := lt_of_not_ge above
      apply base.trans (positive_large_tail (E k) (edge4 height top) _)
      intro e he
      have notSmall := large k hk e he
      obtain ⟨z,hz⟩ := live k hk e he
      have col := (mem_dividedAxis (by omega : 0 < e)).mp hz
      exact long_divisor_ge_bin_edge h1 (by norm_num) choices top (by norm_num [gross])
        col (by omega) (dvd_mul_right e z)
  have short := short_profile massNonneg h0 (T.image Prod.snd) cap
  have q := mixed_from_short T (rho:=density) (a:=1/2) (t:=1/2) (B:=0) (by norm_num)
    area dom (fun j _ => profile_nonneg massNonneg n j)
    (by simpa only [zero_sub,neg_mul_neg] using short)
  have c : (1/2:ℝ)*(0.55*H)+(1/2:ℝ)*0=0.275*H := by ring
  simp only [show (1/2+1/2:ℝ)=1 by norm_num,one_mul,c] at q
  refine le_trans (le_of_eq ?_) q
  apply sum_congr rfl
  intro k _
  dsimp only [density]
  rw [sum_mul]
  exact sum_congr rfl (fun _ _ => by ring)

theorem positive_sum_by_bins {n : ℕ} {terminal : ℕ → ℤ}
    (height : 220 ≤ logReference n)
    (choices : ∀ q ∈ ordinarySet (reference n), ∃ w > 0, (terminal q,w) ∈ law q)
    (T : Finset Cell) (E : Cell → Finset ℕ) (inside : T⊆boxesAt n 0 0.4444 terminal)
    (wheel : ∀ k∈T,∀ e∈E k,3998 ≤ e ∧ e.Coprime 210)
    (live : ∀ k∈T,∀ e∈E k,(dividedAxis (longCoordinatesAt n 0.4444 terminal k) e).Nonempty)
    {rho : ℕ → Cell → ℝ} (unit : ∀ k∈T,∀ e∈E k,rho e k ≤ 1) :
    (∑ k∈T,∑ e∈E k,(e:ℝ)^(-(3/2):ℝ)*(rho e k*dyad ((1/2:ℝ)*k.1+k.2))) ≤
      dyad (0.275*height2 n)*G (1/2)*
        (0.00744*G (1/2)*dyad (0.062*height2 n)+
          (3*exp (delta/2))*dyad (0.0528*height2 n)*(0.0344*height2 n+1)) :=
  positive_sum_by_bins_of_mass height choices T E inside (fun k hk e he => (wheel k hk e he).1)
    live unit (by norm_num) (fun k hk => wheel_three_halves (E k) (wheel k hk))

#print axioms positive_sum_by_bins
#print axioms positive_sum_by_bins_of_mass

end
end OppermannP2.ShiftedFoldBinMoments
