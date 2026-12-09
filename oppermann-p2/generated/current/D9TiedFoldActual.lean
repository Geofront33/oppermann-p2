import TiedFoldMoment800
import TiedFoldPrice800
import D9SplitFold

/-! Transport the actual tied fold to three global quotient moments for
an arbitrary physical long-axis boundary. -/

namespace OppermannP2.D9TiedFoldActual

open Finset Real
open TentTailCount (logReference reference cutoff)
open LegendreP2.FullScore (Cell)
open LegendreP2.DyadicPrimeMass (Theta4)
open ScoreSieveDyadicBudget (gross)
open EulerScoreLaw (delta)
open D9Ray1230Assembly (Chart admissibleTerminal)
open D9SplitFold (tiedDivisors tiedContributionOn)
open ShiftedTailTransport (witnessedTailColsAt comparisonAddressSize)
open ShiftedWitnessedFoldMoments (divisorsAt densityAt divisor_wheel_at witnessed_long_read_at)
open ShiftedWitnessedFoldPaid (divisorMass32 divisorMass94)
open ScoreSieveCoprime (TiedPrime tiedEligible tied_fold_mass tied_prime_price32 tied_prime_price94
  dividedAxis quotientBase)
open ShiftedFoldPaid (foldedFee reciprocalEnergy)
open ShiftedFoldTensor (quotientPrice)
open ScoreSieveWordMasks (comparisonCost)
open ScoreSieveShiftedMass (triangularMean shiftWidth)
open PrefixCrossedMomentsAudit (dyad)
open TailHeight (height2 height2_log)
open private abs_mean_le from ShiftedFoldPaid
open private J_nonneg from ShiftedWitnessedFoldPaid
open scoped Classical

noncomputable section

def cellPrice (n A B : ℕ) (b : ℝ) (terminal : ℕ → ℤ) (k : Cell) : ℝ :=
  ∑ e∈tiedDivisors n b terminal k true, quotientPrice n A B e (2^k.1) (2^k.2)
    (1/quotientBase (2^k.1) e) (densityAt n b terminal e k)

theorem total_on_witnessed_columns {n A B : ℕ} {terminal : ℕ → ℤ} {b : ℝ}
    (theta : Theta4) (hn : 2 ≤ n) (ha : n^2 ≤ A) (hab : A ≤ B) (hb : B ≤ n^2+2*n) (wide : 2 ≤ B-A)
    (height : 800 ≤ height2 n) (large : 3 ≤ cutoff n) (xp : 0 < reference n)
    (split0 : 0 ≤ b) (splitUpper : b ≤ 0.467)
    (markCut : (gross-b)/2 ≤ (31/250:ℝ))
    (positiveEdge : 10 ≤ ((31/250:ℝ)-(gross-b))*logReference n-delta)
    (choices : admissibleTerminal n terminal)
    (radius : 0.4949*dyad (height2 n/2) ≤ (halfRadius (B-A):ℝ))
    (T : Finset Cell) (covered : T⊆OccupiedSupport.boxesAt n 0 b terminal)
    (chart : Chart n) (columns : Cell → Finset ℕ)
    (witnessed : ∀ k ∈ T, columns k ⊆ witnessedTailColsAt n b terminal k true) :
    let W := shiftWidth (logReference n)
    let fee := foldedFee (comparisonCost (comparisonAddressSize n))
    (∑ k∈T,|triangularMean W (fun s => tiedContributionOn n A B s b terminal k (chart k s) (columns k))|) ≤
      fee*(((halfRadius (B-A):ℝ)/logReference n)*TiedFoldMoment800.bodyAt n b divisorMass32 divisorMass94) := by
  intro W fee
  have logHeight : 124 ≤ logReference n := by
    have L := mul_le_mul_of_nonneg_right height (log_nonneg (by norm_num : (1:ℝ)≤2))
    rw [height2_log] at L
    linarith only [L,Real.log_two_gt_d9]
  have W0 : 0 < W := by simp [W,shiftWidth]
  have fee0 : 0 ≤ fee := by unfold fee foldedFee; positivity [J_nonneg n]
  let price := cellPrice n A B b terminal
  let E := fun k => tiedDivisors n b terminal k true
  have support (k : Cell) (e : ℕ) (he : e∈E k) : e∈divisorsAt n b terminal k true :=
    (mem_filter.mp he).1
  have quotientNorm (k : Cell) (e : ℕ) (he : e∈E k) (hk : k∈T) :
      sqrt (reciprocalEnergy (dividedAxis (columns k) e)) ≤
        (1:ℝ)*sqrt (1/quotientBase (2^k.1) e) := by
    have ep := (by decide : 0 < 4001).trans_le (divisor_wheel_at (support k e he)).1
    have box : columns k ⊆ Ico (2^k.1) (2*2^k.1) := fun _ hc =>
      (witnessed_long_read_at large (witnessed k hk hc)).1
    have energy := HeadTailKernelEnergy.energy_le_quotient (by positivity) ep box
    simpa only [one_mul,reciprocalEnergy] using sqrt_le_sqrt energy
  have point (k : Cell) (hk : k∈T) (s : ℕ) :
      |tiedContributionOn n A B s b terminal k (chart k s) (columns k)| ≤ fee*price k := by
    dsimp only [tiedContributionOn,price,cellPrice]
    rw [mul_sum]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e he => by
      simpa only [one_mul] using TiedFoldPrice800.witnessed_fold_price_of_norm_at
        theta hn ha hab hb wide logHeight large splitUpper choices (covered hk) (support k e he)
        (chart k s) (witnessed k hk) zero_le_one (quotientNorm k e he hk))
  have onSupport (e : ℕ) (he : e∈T.biUnion E) : e≠1 ∧ Squarefree e ∧ tiedEligible e := by
    obtain ⟨k,_,hk⟩ := mem_biUnion.mp he
    obtain ⟨divisor,squarefree,tied⟩ := mem_filter.mp hk
    have bound := (divisor_wheel_at divisor).1
    exact ⟨by omega,squarefree,tied⟩
  have mass (power P : ℝ)
      (pay : ∀ S : Finset ℕ, (∀ p∈S,TiedPrime p) → (∑ p∈S,(p:ℝ)^(-power)) ≤ P) (small : P < 2) :=
    tied_fold_mass (fun he => (onSupport 1 he).1 rfl)
      (fun e he => (onSupport e he).2.1) (fun e he => (onSupport e he).2.2) pay small
  have all := TiedFoldMoment800.sum_prices_of_mass_at (A:=A) (B:=B) (includeEmpty:=true)
    theta xp height large split0 splitUpper markCut positiveEdge choices T covered E
    (fun k _ _ he => support k _ he) (fun _ _ _ he => (mem_filter.mp he).2.1)
    (by norm_num [divisorMass32]) (mass (3/2) _ (tied_prime_price32 theta) (by norm_num))
    (mass (9/4) _ (tied_prime_price94 theta) (by norm_num)) radius
  calc
    _ ≤ ∑ k∈T,fee*price k :=
      sum_le_sum (fun k hk => abs_mean_le W0 (fun u _ v _ => point k hk (u+v)))
    _ = fee*(∑ k∈T,price k) := (mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left all fee0

#print axioms total_on_witnessed_columns

end
end OppermannP2.D9TiedFoldActual
