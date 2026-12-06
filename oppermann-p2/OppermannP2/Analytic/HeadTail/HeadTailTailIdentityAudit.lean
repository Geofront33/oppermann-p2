import OppermannP2.Analytic.HeadTail.HeadTailTailBoxAudit
import OppermannP2.Analytic.HeadTail.HeadTailIdentityMomentAudit
import OppermannP2.Analytic.HeadTail.HeadTailAveragePriceAudit

/-! The exact identity term in the low-mark tail expansion pays the
three identity moments, with the four column groups charged together. -/

namespace OppermannP2.HeadTailTailIdentity

open Finset Real HeadTailTailBox HeadTailBoxKernel HeadTailLowFootprint
open TentTailCount (reference cutoff logReference)
open HeadTailActualBox (short_subset)
open ScoreSieveShiftedMass (triangularMean shiftWidth)
open HeadTailAddresses (addressSize)
open ScoreSieveCoprime (dividedAxis quotientBase)
open ScoreSievePhysicalAxes (ordinarySet)
open ScoreSieveWordMasks (comparisonCost)
open PrefixCrossedMomentsAudit (dyad)
open LegendreP2.DyadicPrimeMass (Theta4)
open LegendreP2.FullScore (Cell)
open EulerScoreLaw (law)
open private dyad_pos cast_axis from OppermannP2.Analytic.HeadTail.PrefixCrossedMomentsAudit
open private lambda from OppermannP2.Analytic.HeadTail.HeadTailLowScalarAudit
open private height2_log from OppermannP2.Analytic.HeadTail.HeadTailLowFootprintAudit

noncomputable section

def identityContribution {includeEmpty : Bool}
    (n A B s : ℕ) (terminal : ℕ → ℤ) (k : Cell) (C : Cuts n includeEmpty) : ℝ :=
  ∑ g : Bool × Bool, foldGroup n A B s terminal k C 1 g

def densityAt (n : ℕ) (terminal : ℕ → ℤ) (k : Cell) : ℝ :=
  ((tailRows n terminal k).card:ℝ)/dyad k.2

abbrev identityFee (J : ℝ) : ℝ := 1.644*(J*(2*J+1)*(2*J+1))

theorem box_degree {n : ℕ} {terminal : ℕ → ℤ} {k : Cell}
    (xp : 0 < reference n) (height : 1000 ≤ logReference n)
    (choices : ∀ p ∈ ordinarySet (reference n), ∃ w > 0, (terminal p,w) ∈ law p)
    (hit : k ∈ boxes n 0 terminal) :
    log ((2^k.1:ℕ):ℝ)+log ((2^k.2:ℕ):ℝ) ≤ (11/20:ℝ)*logReference n := by
  have geom := (box_bounds xp height choices hit).2.2
  have log2 : 0 < log (2:ℝ) := log_pos (by norm_num)
  push_cast
  rw [log_pow,log_pow,←add_mul]
  have scaled := mul_le_mul_of_nonneg_right geom log2.le
  rw [mul_assoc, height2_log n] at scaled
  exact scaled

theorem identity_energy {n : ℕ} {terminal : ℕ → ℤ} {k : Cell} {includeEmpty : Bool}
    (large : 3 ≤ cutoff n) (longIndex : 0 < k.1) :
    reciprocalEnergy (dividedAxis (tailCols n terminal k includeEmpty) 1) ≤ 1/(4*((2^k.1:ℕ):ℝ)) := by
  obtain ⟨j,jEq⟩ := Nat.exists_eq_succ_of_ne_zero longIndex.ne'
  have ev : Even (2^k.1:ℕ) := by
    refine ⟨2^j,?_⟩
    rw [jEq,pow_succ]
    omega
  rw [divided_axis_identity]
  exact ScoreSieveOddReciprocalMomentExperiment.odd_square_reciprocal_sum _ (by positivity) ev
    (fun c hc => ⟨(mem_Ico.mp (long_box large hc)).1,(mem_Ico.mp (long_box large hc)).2,long_odd large c hc⟩)

theorem identity_box {n A B s : ℕ} {terminal : ℕ → ℤ} {k : Cell} {includeEmpty : Bool}
    (theta : Theta4) (hn : 2 ≤ n) (ha : n^2 ≤ A) (hab : A ≤ B) (hb : B ≤ n^2+2*n) (wide : 2 ≤ B-A)
    (height : 1000 ≤ logReference n) (large : 3 ≤ cutoff n) (xp : 0 < reference n)
    (choices : ∀ p ∈ ordinarySet (reference n), ∃ w > 0, (terminal p,w) ∈ law p)
    (hit : k ∈ boxes n 0 terminal) (longIndex : 0 < k.1) (C : Cuts n includeEmpty) :
    |identityContribution n A B s terminal k C| ≤
      identityFee (comparisonCost (addressSize n))*
        HeadTailIdentityPrice.boxPrice n A B k (densityAt n terminal k) := by
  have rho0 : 0 ≤ densityAt n terminal k :=
    div_nonneg (Nat.cast_nonneg _) (dyad_pos _).le
  have localDensity : ((dividedAxis (tailRows n terminal k) 1).card:ℝ) ≤
      densityAt n terminal k * quotientBase (2^k.2) 1 := by
    have baseEq : quotientBase (2^k.2) 1 = 2^k.2 := by
      simp only [quotientBase,Nat.cast_one,div_one,Nat.ceil_natCast]
    rw [divided_axis_identity,baseEq,densityAt,cast_axis]
    rw [div_mul_cancel₀ _ (dyad_pos _).ne']
  have priced := quotient_bound (s:=s) theta hn ha hab hb wide height large (by decide : 0 < (1:ℕ)) choices C rho0
    (box_degree xp height choices hit) (identity_energy large longIndex) localDensity
  have fee (J : ℝ) : HeadTailBoxKernel.tailFee 1 J = J*(2*J+1)^2 := by
    unfold HeadTailBoxKernel.tailFee
    split <;> simp_all
  rw [fee] at priced
  unfold identityContribution HeadTailIdentityPrice.boxPrice
  exact priced.trans_eq (by ring)

theorem identity_on_ray {n A B : ℕ} {terminal : ℕ → ℤ} {includeEmpty : Bool}
    (theta : Theta4) (hn : 2 ≤ n) (ha : n^2 ≤ A) (hab : A ≤ B) (hb : B ≤ n^2+2*n) (wide : 2 ≤ B-A)
    (height : 1000 ≤ logReference n) (large : 3 ≤ cutoff n) (xp : 0 < reference n)
    (choices : ∀ p ∈ ordinarySet (reference n), ∃ w > 0, (terminal p,w) ∈ law p)
    (radius : lambda*dyad (height2 n/2) ≤ (halfRadius (B-A):ℝ))
    (T : Finset Cell) (covered : T ⊆ boxes n 0 terminal) (longIndex : ∀ k∈T, 0 < k.1)
    (chart : Cell → ℕ → Cuts n includeEmpty) :
    let W := shiftWidth (logReference n)
    let J := comparisonCost (addressSize n)
    let h := height2 n
    let r : ℝ := halfRadius (B-A)
    (∑ k∈T,|triangularMean W (fun s => identityContribution n A B s terminal k (chart k s))|) ≤
      (r/logReference n)*(identityFee J*(HeadTailIdentityMoment.diagonalBudget h+
        HeadTailIdentityMoment.positiveBudget h+HeadTailIdentityMoment.inverseBudget h)) := by
  intro W J h r
  have W0 : 0 < W := by simp [W,shiftWidth]
  have J0 : 0 ≤ J := (HeadTailAddresses.padding height).nonneg
  have density (k : Cell) (_ : k∈T) : densityAt n terminal k ≤ ((shortAxis n 0 terminal k.2).card:ℝ)/dyad k.2 :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card
      ((filter_subset ..).trans (short_subset n terminal k)))) (dyad_pos _).le
  have sum := HeadTailIdentityMoment.sum_prices theta xp height choices T covered (densityAt n terminal)
    (fun k _ => div_nonneg (Nat.cast_nonneg _) (dyad_pos _).le) density radius
  calc
    _ ≤ ∑ k∈T,identityFee J*HeadTailIdentityPrice.boxPrice n A B k (densityAt n terminal k) := by
      apply sum_le_sum
      intro k hk
      exact HeadTailAveragePrice.abs_mean_le W0 (fun a _ b _ =>
        identity_box theta hn ha hab hb wide height large xp choices (covered hk) (longIndex k hk) (chart k (a+b)))
    _ ≤ identityFee J * ((r/logReference n)*(HeadTailIdentityMoment.diagonalBudget h+
        HeadTailIdentityMoment.positiveBudget h+HeadTailIdentityMoment.inverseBudget h)) := by
      rw [←mul_sum]
      exact mul_le_mul_of_nonneg_left sum (by unfold identityFee; positivity)
    _ = _ := by ring

#print axioms identity_box
#print axioms identity_on_ray

end
end OppermannP2.HeadTailTailIdentity
