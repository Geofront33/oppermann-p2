import TiedFoldLocalMass800
import ShiftedFoldBinMoments

/-! Pay the folded positive part using all locally forced prime cutoffs. -/

namespace OppermannP2.TiedFoldLocalPositive800

open Finset Real TentTailCount
open LegendreP2.FullScore (Cell)
open LegendreP2.DyadicPrimeMass (Theta4)
open ScoreSievePhysicalAxes (ordinarySet)
open ScoreSieveDyadicBudget (gross)
open ScoreSieveCoprime (dividedAxis mem_dividedAxis)
open EulerScoreLaw (law delta)
open TailHeight (height2 height2_log)
open OccupiedSupport (boxesAt)
open ShiftedActualProjection (longCoordinatesAt)
open ShiftedFoldGeometry (binEdge long_divisor_ge_bin_edge)
open PrefixCrossedMomentsAudit (dyad G)
open HeadTailWindowMoment (mixed_from_short)
open TiedFoldLocalMass800 (divisor_three_halves)
open ShiftedFoldBinMoments (profileAt profileAt_nonneg short_profile_at)
open scoped Classical

noncomputable section

theorem positive_sum_at {n : ℕ} {terminal : ℕ → ℤ} {mass b : ℝ}
    (theta : Theta4) (logLarge : 1 ≤ logReference n)
    (splitUpper : b ≤ 0.467) (markCut : (gross-b)/2 ≤ (31/250:ℝ))
    (edgeFloor : 10 ≤ ((31/250:ℝ)-(gross-b))*logReference n-delta)
    (choices : ∀ q ∈ ordinarySet (reference n), ∃ w > 0, (terminal q,w) ∈ law q)
    (T : Finset Cell) (E : Cell → Finset ℕ) (inside : T⊆boxesAt n 0 b terminal)
    (large : ∀ k∈T,∀ e∈E k,1 < e)
    (square : ∀ k∈T,∀ e∈E k,Squarefree e)
    (live : ∀ k∈T,∀ e∈E k,(dividedAxis (longCoordinatesAt n b terminal k) e).Nonempty)
    {rho : ℕ → Cell → ℝ} (unit : ∀ k∈T,∀ e∈E k,rho e k ≤ 1)
    (massNonneg : 0 ≤ mass)
    (massBound : ∀ k∈T, (∑ e∈E k,(e:ℝ)^(-(3/2):ℝ)) ≤ mass) :
    (∑ k∈T,∑ e∈E k,(e:ℝ)^(-(3/2):ℝ)*(rho e k*dyad ((1/2:ℝ)*k.1+k.2))) ≤
      dyad (0.275*height2 n)*G (1/2)*
        (mass*G (1/2)*dyad (0.062*height2 n)+
          (0.21*exp (delta/2))*dyad ((gross-b)*height2 n/2)*
            max 0 ((3*(gross-b)/2-31/250)*height2 n+1)) := by
  let h := height2 n
  have h0 : 0 ≤ h := div_nonneg (by linarith only [logLarge]) (log_nonneg (by norm_num))
  have area (k : Cell) (hk : k∈T) : (k.1:ℝ)+k.2 ≤ 0.55*h :=
    (OccupiedBoxGeometry.box_bounds_at logLarge splitUpper choices (inside hk)).2.2
  have shortCap (j : ℕ) (hj : j∈T.image Prod.snd) : (j:ℝ) ≤ 3*(gross-b)/2*h := by
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
    simpa only [show gross=(0.55:ℝ) by norm_num [gross]] using
      (OccupiedBoxGeometry.box_bounds_at logLarge splitUpper choices (inside hk)).2.1
  let massAt (k : Cell) : ℝ := ∑ e∈E k,(e:ℝ)^(-(3/2):ℝ)*rho e k
  have dom (k : Cell) (hk : k∈T) : massAt k ≤ profileAt mass 0.21 b (31/250) n k.2 := by
    have base : massAt k ≤ ∑ e∈E k,(e:ℝ)^(-(3/2):ℝ) := by
      apply sum_le_sum
      intro e he
      exact (mul_le_mul_of_nonneg_left (unit k hk e he) (rpow_nonneg (Nat.cast_nonneg _) _)).trans_eq
        (mul_one _)
    unfold profileAt
    split
    · exact base.trans (massBound k hk)
    · rename_i above
      have high : (31/250:ℝ)*h < (k.2:ℝ) := lt_of_not_ge above
      have jLog := mul_lt_mul_of_pos_right high (log_pos (by norm_num : (1:ℝ)<2))
      change (31/250:ℝ)*height2 n*log 2 < (k.2:ℝ)*log 2 at jLog
      rw [mul_assoc,height2_log] at jLog
      have edge : 10 ≤ binEdge n b k.2 := by
        unfold binEdge
        have bound := edgeFloor
        rw [sub_mul] at bound
        exact bound.trans (sub_le_sub_right (sub_le_sub_right jLog.le _) _)
      refine base.trans (divisor_three_halves edge theta _ ?_ (square k hk) ?_)
      · intro one
        exact (lt_irrefl 1) (large k hk 1 one)
      · intro e he p hp
        obtain ⟨z,hz⟩ := live k hk e he
        have ep := (by decide : 0<1).trans (large k hk e he)
        have col := (mem_dividedAxis ep).mp hz
        exact long_divisor_ge_bin_edge logLarge splitUpper choices high markCut
          col (Nat.prime_of_mem_primeFactors hp).one_lt ((Nat.dvd_of_mem_primeFactors hp).trans (dvd_mul_right e z))
  have prof0 (j : ℕ) : 0 ≤ profileAt mass 0.21 b (31/250) n j :=
    profileAt_nonneg massNonneg (by norm_num) n j
  have short := short_profile_at (b:=b) massNonneg (by norm_num : (0:ℝ) ≤ 0.21)
    h0 (by norm_num : (0:ℝ) ≤ 31/250) (T.image Prod.snd) shortCap
  rw [show (31/250:ℝ)*height2 n/2 = 0.062*height2 n by ring] at short
  have pooled := mixed_from_short T (rho:=massAt) (a:=1/2) (t:=1/2) (B:=0) (by norm_num)
    area dom (fun j _ => prof0 j) (by simpa only [zero_sub,neg_mul_neg] using short)
  have c : (1/2:ℝ)*(0.55*h)+(1/2:ℝ)*0=0.275*h := by ring
  simp only [show (1/2+1/2:ℝ)=1 by norm_num,one_mul,c] at pooled
  refine le_trans (le_of_eq ?_) pooled
  apply sum_congr rfl
  intro k _
  dsimp only [massAt]
  rw [sum_mul]
  exact sum_congr rfl (fun _ _ => by ring)

theorem positive_sum {n : ℕ} {terminal : ℕ → ℤ} {mass : ℝ}
    (theta : Theta4) (height : 800 ≤ height2 n) (logLarge : 1 ≤ logReference n)
    (choices : ∀ q ∈ ordinarySet (reference n), ∃ w > 0, (terminal q,w) ∈ law q)
    (T : Finset Cell) (E : Cell → Finset ℕ) (inside : T⊆boxesAt n 0 0.4444 terminal)
    (large : ∀ k∈T,∀ e∈E k,1 < e)
    (square : ∀ k∈T,∀ e∈E k,Squarefree e)
    (live : ∀ k∈T,∀ e∈E k,(dividedAxis (longCoordinatesAt n 0.4444 terminal k) e).Nonempty)
    {rho : ℕ → Cell → ℝ} (unit : ∀ k∈T,∀ e∈E k,rho e k ≤ 1)
    (massNonneg : 0 ≤ mass)
    (massBound : ∀ k∈T, (∑ e∈E k,(e:ℝ)^(-(3/2):ℝ)) ≤ mass) :
    (∑ k∈T,∑ e∈E k,(e:ℝ)^(-(3/2):ℝ)*(rho e k*dyad ((1/2:ℝ)*k.1+k.2))) ≤
      dyad (0.275*height2 n)*G (1/2)*
        (mass*G (1/2)*dyad (0.062*height2 n)+
          (0.21*exp (delta/2))*dyad (0.0528*height2 n)*(0.0344*height2 n+1)) := by
  have L := mul_le_mul_of_nonneg_right height (log_nonneg (by norm_num : (1:ℝ)≤2))
  rw [height2_log] at L
  have edgeFloor : 10 ≤ ((31/250:ℝ)-(gross-0.4444))*logReference n-delta := by
    norm_num [gross,delta]
    linarith only [L,Real.log_two_gt_d9]
  have result := positive_sum_at theta logLarge (by norm_num) (by norm_num [gross])
    edgeFloor choices T E inside large square live unit massNonneg massBound
  have h0 : 0 ≤ height2 n := by linarith only [height]
  rw [show (gross-(0.4444:ℝ))*height2 n/2=0.0528*height2 n by norm_num [gross]; ring,
    show (3*(gross-(0.4444:ℝ))/2-31/250)*height2 n+1=0.0344*height2 n+1 by norm_num [gross],
    max_eq_right (by positivity : 0 ≤ (0.0344:ℝ)*height2 n+1)] at result
  exact result

#print axioms positive_sum_at
#print axioms positive_sum

end
end OppermannP2.TiedFoldLocalPositive800
