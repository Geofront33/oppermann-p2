import ShiftedWitnessedFoldMoments
import ShiftedTiedTailTransport
import TiedFoldEulerMass

/-! Pass two prime-support prices to the three geometric fold moments. -/

namespace OppermannP2.ShiftedWitnessedFoldMoments

open Finset
open ScoreSieveCoprime (TiedPrime tiedEligible tied_fold_mass quotientBase eligible dividedAxis mem_dividedAxis)
open TentTailCount (reference logReference cutoff)
open LegendreP2.FullScore (Cell)
open EulerScoreLaw (law)
open ScoreSievePhysicalAxes (ordinarySet)
open ShiftedFoldTensor (quotientPrice)
open ShiftedTailTransport
open OccupiedSupport (boxesAt)
open PrefixCrossedMomentsAudit (dyad)
open TailHeight (height2)
open scoped Classical

noncomputable section

def tiedDivisors (n : ℕ) (terminal : ℕ → ℤ) (k : Cell) (includeEmpty : Bool) : Finset ℕ :=
  (divisors n terminal k includeEmpty).filter fun e => Squarefree e ∧ tiedEligible e

theorem piece_eq_tied_fold_split_on {n A B s : ℕ} {terminal : ℕ → ℤ} {k : Cell}
    {includeEmpty : Bool} {S : Finset ℕ}
    (subset : S ⊆ witnessedTailColsAt n boundary terminal k includeEmpty)
    (large : 3 ≤ cutoff n)
    (choices : ∀ p∈ordinarySet (reference n),∃ w>0,(terminal p,w)∈law p)
    (C : Cuts n includeEmpty)
    (read : ∀ m∈tailRowsAt n boundary terminal k,∀ c∈tailColsAt n boundary terminal k includeEmpty,
      ShiftedActualProjection.coefficientAt n s boundary terminal (m,c) =
        if m.Coprime c ∧ testsAt n s boundary terminal C m c then
          HeadTailCoefficient.signedAxes n m c*(orderWeight n terminal m c).re else 0) :
    let R := tailRowsAt n boundary terminal k
    (∑ m ∈ R, ∑ c ∈ S, ShiftedActualProjection.coefficientAt n s boundary terminal (m,c)*
      ScoreSieveOddTent.discrepancy (B-A) A (m*c)) = foldGroupOn n A B s boundary terminal C 1 R S +
      ∑ e∈tiedDivisors n terminal k includeEmpty,
        (ArithmeticFunction.moebius e:ℝ)*foldGroupOn n A B s boundary terminal C e R S := by
  intro R
  have tailSubset : S ⊆ tailColsAt n boundary terminal k includeEmpty := subset.trans inter_subset_left
  rw [piece_eq_tied_folds_on_at tailSubset large choices C read]
  let F := (range (2*2^k.2+1)).filter eligible
  let H := (F.filter tiedEligible).filter Squarefree
  let f (e : ℕ) := (ArithmeticFunction.moebius e:ℝ)*foldGroupOn n A B s boundary terminal C e R S
  have one : 1 ∈ H := by
    have positive : 0 < 2*(2:ℕ)^k.2 := by positivity
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega), Or.inl rfl⟩,
      by simp [tiedEligible]⟩, squarefree_one⟩
  have liveSubset : tiedDivisors n terminal k includeEmpty ⊆ H.erase 1 := by
    intro e he
    obtain ⟨inDiv,sq,tied⟩ := mem_filter.mp he
    obtain ⟨base,_⟩ := mem_filter.mp inDiv
    obtain ⟨nonidentity,inWheel⟩ := mem_erase.mp base
    exact mem_erase.mpr ⟨nonidentity,mem_filter.mpr ⟨mem_filter.mpr ⟨inWheel,tied⟩,sq⟩⟩
  have restrict : (∑ e∈H.erase 1,f e) = ∑ e∈tiedDivisors n terminal k includeEmpty,f e := by
    symm
    apply sum_subset liveSubset
    intro e he outside
    obtain ⟨nonidentity,inH⟩ := mem_erase.mp he
    obtain ⟨inner,sq⟩ := mem_filter.mp inH
    obtain ⟨inWheel,tied⟩ := mem_filter.mp inner
    have ep : 0 < e := by
      rcases (mem_filter.mp inWheel).2 with rfl | ⟨h,_⟩ <;> omega
    have unused : ¬((dividedAxis R e).Nonempty ∧ (dividedAxis S e).Nonempty) :=
      fun ⟨rowLive,c,hc⟩ => outside (mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_erase.mpr ⟨nonidentity,inWheel⟩,
          rowLive,c,(mem_dividedAxis ep).mpr (subset ((mem_dividedAxis ep).mp hc))⟩,sq,tied⟩)
    by_cases rowLive : (dividedAxis R e).Nonempty
    · have empty : dividedAxis S e = ∅ := not_nonempty_iff_eq_empty.mp fun col => unused ⟨rowLive,col⟩
      simp [f,foldGroupOn,empty]
    · simp [f,foldGroupOn,not_nonempty_iff_eq_empty.mp rowLive]
  change (∑ e∈H,f e) = _
  rw [←sum_erase_add H f one,restrict]
  simp [f,add_comm]

theorem piece_eq_tied_fold_split {n A B s : ℕ} {terminal : ℕ → ℤ} {k : Cell}
    {includeEmpty : Bool}
    (mono : OccupiedSupport.pairsAt n s boundary terminal ⊆ OccupiedSupport.pairsAt n 0 boundary terminal)
    (large : 3 ≤ cutoff n)
    (choices : ∀ p∈ordinarySet (reference n),∃ w>0,(terminal p,w)∈law p)
    (C : Cuts n includeEmpty)
    (read : ∀ m∈tailRowsAt n boundary terminal k,∀ c∈tailColsAt n boundary terminal k includeEmpty,
      ShiftedActualProjection.coefficientAt n s boundary terminal (m,c) =
        if m.Coprime c ∧ testsAt n s boundary terminal C m c then
          HeadTailCoefficient.signedAxes n m c*(orderWeight n terminal m c).re else 0) :
    let R := tailRowsAt n boundary terminal k
    let S := witnessedTailColsAt n boundary terminal k includeEmpty
    pieceAt n A B s boundary terminal k includeEmpty = foldGroupOn n A B s boundary terminal C 1 R S +
      ∑ e∈tiedDivisors n terminal k includeEmpty,
        (ArithmeticFunction.moebius e:ℝ)*foldGroupOn n A B s boundary terminal C e R S := by
  intro R S
  have projection := ShiftedActualProjection.sum_on_witnessed_columns_at
    (pay := fun m c => ScoreSieveOddTent.discrepancy (B-A) A (m*c)) mono
    (show R ⊆ ShiftedActualProjection.shortCoordinatesAt n boundary terminal k from filter_subset _ _)
    (show tailColsAt n boundary terminal k includeEmpty ⊆
      ShiftedActualProjection.longCoordinatesAt n boundary terminal k from filter_subset _ _)
  unfold pieceAt
  rw [←projection]
  exact piece_eq_tied_fold_split_on Subset.rfl large choices C read

theorem sum_tied_prices_of_prime_mass {n A B : ℕ} {terminal : ℕ → ℤ} {includeEmpty : Bool}
    {prime32 prime94 : ℝ}
    (xp : 0 < reference n) (height : 220 ≤ logReference n) (large : 3 ≤ cutoff n)
    (choices : ∀ q ∈ ordinarySet (reference n), ∃ w > 0, (terminal q,w) ∈ law q)
    (T : Finset Cell) (covered : T⊆boxesAt n 0 boundary terminal)
    (pay32 : ∀ S : Finset ℕ, (∀ p∈S,TiedPrime p) → (∑ p∈S,(p:ℝ)^(-(3/2):ℝ)) ≤ prime32)
    (pay94 : ∀ S : Finset ℕ, (∀ p∈S,TiedPrime p) → (∑ p∈S,(p:ℝ)^(-(9/4):ℝ)) ≤ prime94)
    (small32 : prime32 < 2) (small94 : prime94 < 2)
    (radius : 0.4949*dyad (height2 n/2) ≤ (halfRadius (B-A):ℝ)) :
    (∑ k∈T,∑ e∈tiedDivisors n terminal k includeEmpty,quotientPrice n A B e (2^k.1) (2^k.2)
      (1/quotientBase (2^k.1) e) (density n terminal e k)) ≤
      ((halfRadius (B-A):ℝ)/logReference n)*bodyOfMass n (2*prime32/(2-prime32)) (2*prime94/(2-prime94)) := by
  let E := fun k => tiedDivisors n terminal k includeEmpty
  have priceNonneg : 0 ≤ prime32 := by simpa using pay32 ∅ (by simp)
  have onSupport (e : ℕ) (he : e∈T.biUnion E) : e≠1 ∧ Squarefree e ∧ tiedEligible e := by
    obtain ⟨k,_,hk⟩ := mem_biUnion.mp he
    obtain ⟨divisor,squarefree,tied⟩ := mem_filter.mp hk
    have large := (divisor_wheel divisor).1
    exact ⟨by omega,squarefree,tied⟩
  have mass (power P : ℝ)
      (pay : ∀ S : Finset ℕ, (∀ p∈S,TiedPrime p) → (∑ p∈S,(p:ℝ)^(-power)) ≤ P) (small : P < 2) :=
    tied_fold_mass (fun he => (onSupport 1 he).1 rfl)
      (fun e he => (onSupport e he).2.1) (fun e he => (onSupport e he).2.2) pay small
  exact sum_witnessed_prices_of_mass xp height large choices T covered E (fun _ _ => filter_subset _ _)
    (div_nonneg (mul_nonneg (by norm_num) priceNonneg) (by linarith))
    (mass (3/2) prime32 pay32 small32) (mass (9/4) prime94 pay94 small94) radius

#print axioms sum_tied_prices_of_prime_mass
#print axioms piece_eq_tied_fold_split

end
end OppermannP2.ShiftedWitnessedFoldMoments
