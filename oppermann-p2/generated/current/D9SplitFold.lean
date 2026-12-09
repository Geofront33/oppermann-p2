import D9SplitChart
import ShiftedTiedTailTransport

/-! Pass two prime-support prices to the three geometric fold moments. -/

namespace OppermannP2.D9SplitFold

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
open D9Ray1230Assembly (Chart admissibleTerminal)
open D9Ray1077Assembly (lowColumns markBoundary)
open D9SplitChart (ChartSpec witnessedLow witnessed_low_subset)
open MarkedBoundarySplit (lowBox lowBox_on_projections)
open ShiftedActualProjection (coefficientAt longCoordinatesAt shortCoordinatesAt witnessedColumnsAt sum_on_witnessed_columns_at)
open ShiftedLowSplit1230 (headShortCoordinates partition_short)
open ScoreSievePhysicalPackets (columnWord)
open private short_read_at long_read_at from ShiftedTailTransport
open scoped Classical

noncomputable section

/-- The same live squarefree tie family for any physical long split. -/
def tiedDivisors (n : ℕ) (b : ℝ) (terminal : ℕ → ℤ) (k : Cell) (includeEmpty : Bool) : Finset ℕ :=
  ((((range (2*2^k.2+1)).filter eligible).erase 1).filter fun e =>
    (dividedAxis (tailRowsAt n b terminal k) e).Nonempty ∧
      (dividedAxis (witnessedTailColsAt n b terminal k includeEmpty) e).Nonempty).filter fun e =>
        Squarefree e ∧ tiedEligible e

def tiedContributionOn (n A B s : ℕ) (b : ℝ) (terminal : ℕ → ℤ) (k : Cell)
    {includeEmpty : Bool} (chart : Cuts n includeEmpty) (columns : Finset ℕ) : ℝ :=
  ∑ e∈tiedDivisors n b terminal k includeEmpty, (ArithmeticFunction.moebius e:ℝ)*
    foldGroupOn n A B s b terminal chart e (tailRowsAt n b terminal k) columns

theorem piece_eq_tied_fold_split_on {n A B s : ℕ} {terminal : ℕ → ℤ} {k : Cell}
    {boundary : ℝ} {includeEmpty : Bool} {S : Finset ℕ}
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
      ∑ e∈tiedDivisors n boundary terminal k includeEmpty,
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
  have liveSubset : tiedDivisors n boundary terminal k includeEmpty ⊆ H.erase 1 := by
    intro e he
    obtain ⟨inDiv,sq,tied⟩ := mem_filter.mp he
    obtain ⟨base,_⟩ := mem_filter.mp inDiv
    obtain ⟨nonidentity,inWheel⟩ := mem_erase.mp base
    exact mem_erase.mpr ⟨nonidentity,mem_filter.mpr ⟨mem_filter.mpr ⟨inWheel,tied⟩,sq⟩⟩
  have restrict : (∑ e∈H.erase 1,f e) = ∑ e∈tiedDivisors n boundary terminal k includeEmpty,f e := by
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


def headLow (n A B s : ℕ) (b : ℝ) (terminal : ℕ → ℤ) (k : Cell) : ℝ :=
  ∑ m ∈ headShortCoordinates n b terminal k,
    ∑ c ∈ lowColumns n (longCoordinatesAt n b terminal k),
      coefficientAt n s b terminal (m,c)*ScoreSieveOddTent.discrepancy (B-A) A (m*c)

/-- Low columns are filtered once. The shift scans, the coprimality
expansion, and the original set of candidate quotients are shared. -/
theorem low_box_eq_head_identity_fold {n A B : ℕ} (s : ℕ) {b : ℝ} {terminal : ℕ → ℤ} {k : Cell}
    (large : 3 ≤ cutoff n) (nonunit : 0 < k.2) (choices : admissibleTerminal n terminal)
    (chart : Chart n) (read : ChartSpec n b terminal chart) :
    lowBox n A B s b markBoundary terminal k = headLow n A B s b terminal k +
      foldGroupOn n A B s b terminal (chart k s) 1 (tailRowsAt n b terminal k)
        (witnessedLow n b terminal k) +
      tiedContributionOn n A B s b terminal k (chart k s) (witnessedLow n b terminal k) := by
  let R := tailRowsAt n b terminal k
  let C := lowColumns n (longCoordinatesAt n b terminal k)
  let f (m c : ℕ) := coefficientAt n s b terminal (m,c)*ScoreSieveOddTent.discrepancy (B-A) A (m*c)
  have projection := sum_on_witnessed_columns_at (pay := fun m c => ScoreSieveOddTent.discrepancy (B-A) A (m*c))
    (OccupiedSupport.pairs_at_shift_mono (Nat.zero_le s))
    (show R ⊆ shortCoordinatesAt n b terminal k from filter_subset _ _)
    (show C ⊆ longCoordinatesAt n b terminal k from filter_subset _ _)
  have columnEq : C ∩ witnessedColumnsAt n b terminal k R = witnessedLow n b terminal k := by
    ext c
    simp [R,C,witnessedLow,lowColumns,witnessedTailColsAt,tailColsAt]
    tauto
  have tail : (∑ m ∈ R, ∑ c ∈ C, f m c) = ∑ m ∈ R, ∑ c ∈ witnessedLow n b terminal k, f m c := by
    rw [←columnEq]
    exact projection.symm
  obtain ⟨disjoint,cover⟩ := partition_short (terminal:=terminal) (b:=b) large nonunit
  rw [lowBox_on_projections,←cover,sum_union disjoint]
  change headLow n A B s b terminal k + (∑ m ∈ R, ∑ c ∈ C, f m c) = _
  rw [tail,piece_eq_tied_fold_split_on (witnessed_low_subset n b terminal k) large choices (chart k s) (read k s),
    tiedContributionOn,add_assoc]

def identityLow (n A B s : ℕ) (b : ℝ) (terminal : ℕ → ℤ) (k : Cell) (chart : Chart n) : ℝ :=
  foldGroupOn n A B s b terminal (chart k s) 1 (tailRowsAt n b terminal k)
    (witnessedLow n b terminal k)

theorem identity_low_split (n A B s : ℕ) (b : ℝ) (terminal : ℕ → ℤ) (k : Cell) (chart : Chart n) :
    let R := tailRowsAt n b terminal k
    let C := witnessedLow n b terminal k
    identityLow n A B s b terminal k chart =
      foldGroupOn n A B s b terminal (chart k s) 1 R (C.filter fun c => columnWord n c = []) +
      foldGroupOn n A B s b terminal (chart k s) 1 R (C.filter fun c => columnWord n c ≠ []) := by
  intro R C
  simp only [identityLow,foldGroupOn,HeadTailBoxKernel.divided_axis_identity,one_mul,←sum_add_distrib,sum_filter]
  apply sum_congr rfl
  intro m _
  exact sum_congr rfl fun c _ => by by_cases h : columnWord n c = [] <;> simp [h]


def nonemptyColumns (n : ℕ) (b : ℝ) (terminal : ℕ → ℤ) (k : Cell) : Finset ℕ :=
  (witnessedLow n b terminal k).filter fun c => columnWord n c ≠ []

theorem columns_witnessed {n m : ℕ} {b : ℝ} {terminal : ℕ → ℤ} {k : Cell}
    (hm : m ∈ nonemptyColumns n b terminal k) :
    m ∈ witnessedTailColsAt n b terminal k false := by
  obtain ⟨low, nonempty⟩ := mem_filter.mp hm
  have w := witnessed_low_subset n b terminal k low
  obtain ⟨col, witness⟩ := mem_inter.mp w
  exact mem_inter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp col).1, Or.inr nonempty⟩, witness⟩

theorem columns_mark_cap {n m : ℕ} {b : ℝ} {terminal : ℕ → ℤ} {k : Cell}
    (hm : m ∈ nonemptyColumns n b terminal k) :
    Real.log (ScoreSievePhysicalPackets.mark n m : ℝ) ≤ markBoundary*logReference n :=
  (mem_filter.mp (mem_filter.mp hm).1).2

def nonemptyLow (n A B s : ℕ) (b : ℝ) (terminal : ℕ → ℤ) (k : Cell) (chart : Chart n) : ℝ :=
  foldGroupOn n A B s b terminal (chart k s) 1 (tailRowsAt n b terminal k) (nonemptyColumns n b terminal k)

/-- The empty-middle identity has no shared ordinary factor. It may be
priced directly on the physical low marked columns. -/
theorem empty_low_physical {n A B s : ℕ} {b : ℝ} {terminal : ℕ → ℤ} {k : Cell}
    (large : 3 ≤ cutoff n) (chart : Chart n) (read : ChartSpec n b terminal chart) :
    let R := tailRowsAt n b terminal k
    let C := (lowColumns n (tailColsAt n b terminal k true)).filter (fun c => columnWord n c = [])
    foldGroupOn n A B s b terminal (chart k s) 1 R
        ((witnessedLow n b terminal k).filter fun c => columnWord n c = []) =
      ∑ m ∈ R, ∑ c ∈ C,
        coefficientAt n s b terminal (m,c)*ScoreSieveOddTent.discrepancy (B-A) A (m*c) := by
  intro R C
  have columnEq : ((witnessedLow n b terminal k).filter fun c => columnWord n c = []) =
      C ∩ witnessedColumnsAt n b terminal k R := by
    ext c
    simp only [R,C,witnessedLow,lowColumns,witnessedTailColsAt,mem_inter,mem_filter]
    tauto
  have cs : C ⊆ tailColsAt n b terminal k true := (filter_subset _ _).trans (filter_subset _ _)
  have projection := sum_on_witnessed_columns_at (pay := fun m c => ScoreSieveOddTent.discrepancy (B-A) A (m*c))
    (OccupiedSupport.pairs_at_shift_mono (Nat.zero_le s))
    (show R ⊆ shortCoordinatesAt n b terminal k from filter_subset _ _)
    (cs.trans (filter_subset _ _))
  rw [columnEq,←projection]
  simp only [foldGroupOn,HeadTailBoxKernel.divided_axis_identity,one_mul]
  apply sum_congr rfl
  intro m hm
  apply sum_congr rfl
  intro c hc
  have hc' := (mem_inter.mp hc).1
  have empty : columnWord n c = [] := (mem_filter.mp hc').2
  have rv := (short_read_at large hm).1
  have cv := (long_read_at large (cs hc')).1
  have cop : m.Coprime c := by
    by_contra fail
    have gp := Nat.gcd_pos_of_pos_left c rv.1
    change m.gcd c ≠ 1 at fail
    have hg : 1 < m.gcd c := by omega
    obtain ⟨_,_,hit⟩ := HeadTailFoldTransport.shared_prime hg rv cv.1
      (Nat.gcd_dvd_left m c) (Nat.gcd_dvd_right m c)
    simp [empty] at hit
  rw [read k s m hm c (cs hc')]
  unfold payoffAt
  by_cases h : testsAt n s b terminal (chart k s) m c
  · rw [ite_eq_left h,ite_eq_left (And.intro cop h)]
  · rw [ite_eq_right h,ite_eq_right (fun pass : m.Coprime c ∧ _ => h pass.2),zero_mul]

#print axioms piece_eq_tied_fold_split_on
#print axioms low_box_eq_head_identity_fold
#print axioms empty_low_physical

end
end OppermannP2.D9SplitFold
