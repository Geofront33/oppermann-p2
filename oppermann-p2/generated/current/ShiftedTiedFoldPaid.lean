import D9Ray1230Assembly
import ShiftedTiedFoldMoments
import ShiftedTiedFoldScalar
import TiedFoldPrimePrices

/-! Use the two certified prime prices on the nonidentity part of the
actual, commonly shifted sieve decomposition. -/

namespace OppermannP2.ShiftedWitnessedFoldPaid

open Finset
open TentTailCount (logReference reference cutoff)
open LegendreP2.FullScore (Cell)
open LegendreP2.DyadicPrimeMass (Theta4)
open ScoreSieveCoprime (quotientBase tied_prime_price32 tied_prime_price94)
open ScoreSieveShiftedMass (triangularMean shiftWidth)
open ScoreSieveWordMasks (comparisonCost)
open ShiftedTailTransport
open ShiftedFoldTensor (quotientPrice)
open ShiftedFoldPaid (foldedFee)
open ShiftedWitnessedFoldMoments
open D9Ray1230Assembly (Chart ChartSpec admissibleTerminal)
open PrefixCrossedMomentsAudit (dyad)
open TailHeight (height2 height2_log)
open private abs_mean_le from ShiftedFoldPaid
open private J_nonneg from ShiftedWitnessedFoldPaid

noncomputable section

abbrev divisorMass32 : ℝ := 2*0.001508267/(2-0.001508267)
abbrev divisorMass94 : ℝ := 2*0.00000056581/(2-0.00000056581)

def tiedContributionOn (n A B s : ℕ) (terminal : ℕ → ℤ) (k : Cell)
    {includeEmpty : Bool} (chart : Cuts n includeEmpty) (columns : Finset ℕ) : ℝ :=
  ∑ e∈tiedDivisors n terminal k includeEmpty, (ArithmeticFunction.moebius e:ℝ)*
    foldGroupOn n A B s boundary terminal chart e (tailRowsAt n boundary terminal k) columns

/-- The original nonidentity contribution equals a sum on live, squarefree
divisors all of whose prime factors can participate in a same-charge tie. -/
theorem contribution_on_tied_divisors {n A B s : ℕ} {terminal : ℕ → ℤ} {k : Cell}
    (large : 3 ≤ cutoff n) (choices : admissibleTerminal n terminal)
    (chart : Chart n) (read : ChartSpec n terminal chart) :
    contribution n A B s terminal k (chart k s) =
      ∑ e∈tiedDivisors n terminal k true, (ArithmeticFunction.moebius e:ℝ)*
        foldGroupOn n A B s boundary terminal (chart k s) e (tailRowsAt n boundary terminal k)
          (witnessedTailColsAt n boundary terminal k true) := by
  have mono := OccupiedSupport.pairs_at_shift_mono (n:=n) (b:=boundary) (terminal:=terminal) (Nat.zero_le s)
  have original := piece_eq_fold_split (A:=A) (B:=B) mono large choices (chart k s) (read k s)
  have tied := piece_eq_tied_fold_split (A:=A) (B:=B) mono large choices (chart k s) (read k s)
  exact add_left_cancel (original.symm.trans tied)

theorem witnessed_tied_folded_on_ray_subset {n A B : ℕ} {terminal : ℕ → ℤ}
    (theta : Theta4) (hn : 2 ≤ n) (ha : n^2 ≤ A) (hab : A ≤ B) (hb : B ≤ n^2+2*n) (wide : 2 ≤ B-A)
    (height : 220 ≤ logReference n) (large : 3 ≤ cutoff n) (xp : 0 < reference n)
    (choices : admissibleTerminal n terminal)
    (radius : 0.4949*dyad (height2 n/2) ≤ (halfRadius (B-A):ℝ))
    (T : Finset Cell) (covered : T⊆OccupiedSupport.boxesAt n 0 boundary terminal)
    (chart : Chart n) (columns : Cell → Finset ℕ)
    (witnessed : ∀ k ∈ T, columns k ⊆ witnessedTailColsAt n boundary terminal k true) :
    let W := shiftWidth (logReference n)
    let fee := foldedFee (comparisonCost (comparisonAddressSize n))
    (∑ k∈T,|triangularMean W (fun s => tiedContributionOn n A B s terminal k (chart k s) (columns k))|) ≤
      ((halfRadius (B-A):ℝ)/logReference n)*(fee*bodyOfMass n divisorMass32 divisorMass94) := by
  intro W fee
  let price (k : Cell) (e : ℕ) :=
    quotientPrice n A B e (2^k.1) (2^k.2) (1/quotientBase (2^k.1) e) (density n terminal e k)
  have W0 : 0 < W := by simp [W,shiftWidth]
  have fee0 : 0 ≤ fee := by unfold fee foldedFee; positivity [J_nonneg n]
  have point (k : Cell) (hk : k∈T) (s : ℕ) :
      |tiedContributionOn n A B s terminal k (chart k s) (columns k)| ≤
        fee*∑ e∈tiedDivisors n terminal k true,price k e := by
    rw [tiedContributionOn,mul_sum]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e he =>
      witnessed_fold_price_on theta hn ha hab hb wide ((by norm_num : (124:ℝ)≤220).trans height)
        large choices (covered hk) (mem_filter.mp he).1 (chart k s) (witnessed k hk))
  have overall := sum_tied_prices_of_prime_mass (A:=A) (B:=B) (includeEmpty:=true) xp height large choices
    T covered (tied_prime_price32 theta) (tied_prime_price94 theta) (by norm_num) (by norm_num) radius
  calc
    _ ≤ ∑ k∈T,fee*∑ e∈tiedDivisors n terminal k true,price k e :=
      sum_le_sum (fun k hk => abs_mean_le W0 (fun u _ v _ => point k hk (u+v)))
    _ = fee*∑ k∈T,∑ e∈tiedDivisors n terminal k true,price k e := by rw [mul_sum]
    _ ≤ fee*(((halfRadius (B-A):ℝ)/logReference n)*bodyOfMass n divisorMass32 divisorMass94) :=
      mul_le_mul_of_nonneg_left overall fee0
    _ = _ := by ring

/-- One bound valid for every height at or above 1077, including after
restricting the marked columns independently of the chart. -/
theorem witnessed_tied_folded_fee_at1077_subset {n A B : ℕ} {terminal : ℕ → ℤ}
    (theta : Theta4) (hn : 2 ≤ n) (ha : n^2 ≤ A) (hab : A ≤ B) (hb : B ≤ n^2+2*n) (wide : 2 ≤ B-A)
    (height : 1077 ≤ height2 n) (large : 3 ≤ cutoff n) (xp : 0 < reference n)
    (choices : admissibleTerminal n terminal)
    (radius : 0.4949*dyad (height2 n/2) ≤ (halfRadius (B-A):ℝ))
    (T : Finset Cell) (covered : T⊆OccupiedSupport.boxesAt n 0 boundary terminal)
    (chart : Chart n) (columns : Cell → Finset ℕ)
    (witnessed : ∀ k ∈ T, columns k ⊆ witnessedTailColsAt n boundary terminal k true) :
    let W := shiftWidth (logReference n)
    (∑ k∈T,|triangularMean W (fun s => tiedContributionOn n A B s terminal k (chart k s) (columns k))|) ≤
      ((halfRadius (B-A):ℝ)/logReference n)*(0.000369*0.56/(31/250)) := by
  intro W
  have L := mul_le_mul_of_nonneg_right height (Real.log_nonneg (by norm_num : (1:ℝ)≤2))
  rw [height2_log] at L
  have at220 : 220 ≤ logReference n := by linarith only [L,Real.log_two_gt_d9]
  apply (witnessed_tied_folded_on_ray_subset theta hn ha hab hb wide at220 large xp choices radius
    T covered chart columns witnessed).trans
  have q : (0:ℝ) < (31/250)/0.56 := by norm_num
  have bound := (le_div_iff₀ q).mpr (show
    (foldedFee (comparisonCost (comparisonAddressSize n))*bodyOfMass n divisorMass32 divisorMass94)*
      ((31/250:ℝ)/0.56) ≤ 0.000369 by
    rw [mul_comm,←mul_assoc]
    exact ShiftedTiedFoldScalar.normalized_fee height)
  exact mul_le_mul_of_nonneg_left (bound.trans_eq (by norm_num)) (by positivity)

theorem witnessed_tied_folded_fee_at1077 {n A B : ℕ} {terminal : ℕ → ℤ}
    (theta : Theta4) (hn : 2 ≤ n) (ha : n^2 ≤ A) (hab : A ≤ B) (hb : B ≤ n^2+2*n) (wide : 2 ≤ B-A)
    (height : 1077 ≤ height2 n) (large : 3 ≤ cutoff n) (xp : 0 < reference n)
    (choices : admissibleTerminal n terminal)
    (radius : 0.4949*dyad (height2 n/2) ≤ (halfRadius (B-A):ℝ))
    (T : Finset Cell) (covered : T⊆OccupiedSupport.boxesAt n 0 boundary terminal)
    (chart : Chart n) (read : ChartSpec n terminal chart) :
    let W := shiftWidth (logReference n)
    (∑ k∈T,|triangularMean W (fun s => contribution n A B s terminal k (chart k s))|) ≤
      ((halfRadius (B-A):ℝ)/logReference n)*(0.000369*0.56/(31/250)) := by
  intro W
  simp_rw [contribution_on_tied_divisors large choices chart read]
  exact witnessed_tied_folded_fee_at1077_subset theta hn ha hab hb wide height large xp choices radius
    T covered chart (fun k => witnessedTailColsAt n boundary terminal k true) (fun _ _ => Subset.rfl)

#print axioms contribution_on_tied_divisors
#print axioms witnessed_tied_folded_fee_at1077_subset
#print axioms witnessed_tied_folded_fee_at1077

end
end OppermannP2.ShiftedWitnessedFoldPaid
