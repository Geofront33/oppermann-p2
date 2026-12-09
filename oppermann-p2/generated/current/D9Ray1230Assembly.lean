import PureMarkWindow1230
import ShiftedLowSplit1230
import ShiftedWitnessedFoldScalar
import LoweredThresholdBridge1398

/-! Exact source decomposition for the proposed h ≥ 1230 ray. The
common shift stays inside each terminal assignment, and the occupied
boxes and axes are fixed at shift zero. -/

namespace OppermannP2.D9Ray1230Assembly

open Finset Real LegendreP2
open TentTailCount (reference logReference cutoff)
open TailHeight (height2 height2_log)
open ScoreSievePhysicalAxes (ordinarySet)
open EulerScoreLaw (law)
open ScoreSievePhysicalPackets (columnWord)
open ScoreSieveShiftedMass (triangularMean shiftWidth residue mean_add mean_mono mean_const)
open LegendreP2.FullScore (Cell)
open PrefixCrossedMomentsAudit (dyad)
open ShiftedExceptional1230 (boundary fourierBoxes tinyBoxes wholeBoxes boxContributionAt paymentAt)
open ShiftedLowSplit1230 (headContribution identityTail)
open ShiftedTailTransport (Cuts foldGroupOn payoffAt tailRowsAt tailColsAt witnessedTailColsAt testsAt orderWeight)
open ShiftedActualProjection (coefficientAt)
open private mean_sum from OppermannP2.Analytic.HeadTail.PrefixAssemblyAudit
open private short_read_at long_read_at from ShiftedTailTransport
open scoped Classical

noncomputable section

abbrev admissibleTerminal (n : ℕ) (terminal : ℕ → ℤ) : Prop :=
  ∀ q∈ordinarySet (reference n), ∃ w>0,(terminal q,w)∈law q

abbrev Chart (n : ℕ) := Cell → ℕ → Cuts n true

abbrev ChartSpec (n : ℕ) (terminal : ℕ → ℤ) (chart : Chart n) : Prop :=
  ∀ k s, ∀ m∈tailRowsAt n boundary terminal k, ∀ c∈tailColsAt n boundary terminal k true,
    coefficientAt n s boundary terminal (m,c) =
      if m.Coprime c ∧ testsAt n s boundary terminal (chart k s) m c then
        HeadTailCoefficient.signedAxes n m c * (orderWeight n terminal m c).re else 0

theorem exists_chart_at {n : ℕ} {terminal : ℕ → ℤ} (theta : DyadicPrimeMass.Theta4)
    (height : 124 ≤ logReference n) (large : 3 ≤ cutoff n)
    (choices : admissibleTerminal n terminal) :
    ∃ chart : Chart n, ChartSpec n terminal chart := by
  have localCuts (k : Cell) (s : ℕ) := ShiftedTailTransport.uniform_cuts_at
    (k:=k) (s:=s) (boundary:=boundary) (includeEmpty:=true) theta height
    (by norm_num [boundary]) large choices
  choose chart read using localCuts
  exact ⟨chart,read⟩

theorem exists_chart {n : ℕ} {terminal : ℕ → ℤ} (theta : DyadicPrimeMass.Theta4)
    (height : 846 ≤ logReference n) (large : 3 ≤ cutoff n)
    (choices : admissibleTerminal n terminal) :
    ∃ chart : Chart n, ChartSpec n terminal chart :=
  exists_chart_at theta (le_trans (by norm_num) height) large choices

def thinBoxes (n : ℕ) (terminal : ℕ → ℤ) : Finset Cell :=
  (fourierBoxes n boundary terminal).filter (fun k => k.2 < 4)

def mainBoxes (n : ℕ) (terminal : ℕ → ℤ) : Finset Cell :=
  (fourierBoxes n boundary terminal).filter (fun k => 4 ≤ k.2)

theorem main_boxes_covered {n : ℕ} {terminal : ℕ → ℤ} :
    mainBoxes n terminal ⊆ OccupiedSupport.boxesAt n 0 boundary terminal :=
  (filter_subset _ _).trans (filter_subset _ _)

theorem main_boxes_short {n : ℕ} {terminal : ℕ → ℤ} {k : Cell}
    (hk : k ∈ mainBoxes n terminal) : 4 ≤ k.2 :=
  (mem_filter.mp hk).2

theorem main_boxes_long {n : ℕ} {terminal : ℕ → ℤ} {k : Cell}
    (height : 1230 ≤ height2 n) (hk : k ∈ mainBoxes n terminal) : 0 < k.1 := by
  have long := (mem_filter.mp (mem_filter.mp hk).1).2.1
  exact_mod_cast (show (0:ℝ) < (k.1:ℝ) by linarith only [height,long])

private theorem sum_fourier_split (n : ℕ) (terminal : ℕ → ℤ) (f : Cell → ℝ) :
    (∑ k∈fourierBoxes n boundary terminal,f k) =
      (∑ k∈thinBoxes n terminal,f k)+(∑ k∈mainBoxes n terminal,f k) := by
  rw [thinBoxes,mainBoxes,sum_filter,sum_filter,←sum_add_distrib]
  exact sum_congr rfl fun k _ => by
    by_cases h : k.2 < 4 <;> simp [h,not_le.mpr,not_lt.mp]

def nonemptyCuts {n : ℕ} (C : Cuts n true) : Cuts n false :=
  ⟨C.upper,C.lower,C.upperFit,C.lowerFit⟩

def emptyColumns (n : ℕ) (terminal : ℕ → ℤ) (k : Cell) : Finset ℕ :=
  (witnessedTailColsAt n boundary terminal k true).filter (fun c => columnWord n c = [])

def emptyIdentity (n A B s : ℕ) (terminal : ℕ → ℤ) (k : Cell) (C : Cuts n true) : ℝ :=
  foldGroupOn n A B s boundary terminal C 1 (tailRowsAt n boundary terminal k)
    (emptyColumns n terminal k)

def nonemptyIdentity (n A B s : ℕ) (terminal : ℕ → ℤ) (k : Cell) (C : Cuts n true) : ℝ :=
  foldGroupOn n A B s boundary terminal (nonemptyCuts C) 1 (tailRowsAt n boundary terminal k)
    (witnessedTailColsAt n boundary terminal k false)

/-- Empty-middle columns cannot share an ordinary factor with a short
row. Their identity fold is therefore the actual physical coefficient. -/
theorem empty_identity_physical {n A B s : ℕ} {terminal : ℕ → ℤ} {k : Cell} (chart : Chart n)
    (large : 3 ≤ cutoff n) (read : ChartSpec n terminal chart) :
    emptyIdentity n A B s terminal k (chart k s) =
    ∑ m∈tailRowsAt n boundary terminal k,
      ∑ c∈(tailColsAt n boundary terminal k true).filter (fun c => columnWord n c = []),
        coefficientAt n s boundary terminal (m,c)*ScoreSieveOddTent.discrepancy (B-A) A (m*c) := by
  let cols := (tailColsAt n boundary terminal k true).filter (fun c => columnWord n c = [])
  let rows := tailRowsAt n boundary terminal k
  have readCols : emptyColumns n terminal k =
      cols ∩ ShiftedActualProjection.witnessedColumnsAt n boundary terminal k rows := by
    ext c
    simp only [emptyColumns,witnessedTailColsAt,cols,rows,mem_filter,mem_inter]
    tauto
  have projection := ShiftedActualProjection.sum_on_witnessed_columns_at
    (s:=s) (pay := fun m c => ScoreSieveOddTent.discrepancy (B-A) A (m*c))
    (OccupiedSupport.pairs_at_shift_mono (Nat.zero_le s)) (show rows ⊆ _ from filter_subset _ _)
    (show cols ⊆ _ from (filter_subset _ _).trans (filter_subset _ _))
  unfold emptyIdentity foldGroupOn
  rw [HeadTailBoxKernel.divided_axis_identity,HeadTailBoxKernel.divided_axis_identity,readCols,←projection]
  simp only [one_mul]
  apply sum_congr rfl
  intro m hm
  apply sum_congr rfl
  intro c hc
  have inside := (mem_filter.mp (mem_inter.mp hc).1).1
  have empty := (mem_filter.mp (mem_inter.mp hc).1).2
  have rv := (short_read_at large hm).1
  have cv := (long_read_at large inside).1
  have cop : m.Coprime c := by
    by_contra hc
    have gp := Nat.gcd_pos_of_pos_left c rv.1
    change m.gcd c ≠ 1 at hc
    have hg : 1 < m.gcd c := by omega
    obtain ⟨_,_,hit⟩ := HeadTailFoldTransport.shared_prime hg rv cv.1
      (Nat.gcd_dvd_left m c) (Nat.gcd_dvd_right m c)
    simp [empty] at hit
  rw [read k s m hm c inside]
  unfold payoffAt
  by_cases h : testsAt n s boundary terminal (chart k s) m c
  · rw [ite_eq_left h,ite_eq_left (And.intro cop h)]
  · rw [ite_eq_right h,ite_eq_right (fun pass : m.Coprime c ∧ _ => h pass.2),zero_mul]

private theorem identity_split (n A B s : ℕ) (terminal : ℕ → ℤ) (k : Cell)
    (C : Cuts n true) :
    identityTail n A B s terminal k C =
      emptyIdentity n A B s terminal k C + nonemptyIdentity n A B s terminal k C := by
  have nonemptyCols : witnessedTailColsAt n boundary terminal k false =
      (witnessedTailColsAt n boundary terminal k true).filter (fun c => columnWord n c ≠ []) := by
    ext c
    simp only [witnessedTailColsAt,tailColsAt,mem_inter,mem_filter,Bool.false_eq_true,
      false_or,true_or,and_true]
    tauto
  unfold identityTail emptyIdentity nonemptyIdentity foldGroupOn
  rw [nonemptyCols]
  simp only [HeadTailBoxKernel.divided_axis_identity,one_mul,emptyColumns,←sum_add_distrib,sum_filter]
  apply sum_congr rfl
  intro m _
  apply sum_congr rfl
  intro c _
  have same : payoffAt n A B s boundary terminal (nonemptyCuts C) m c =
      payoffAt n A B s boundary terminal C m c := rfl
  rw [same]
  by_cases h : columnWord n c = [] <;> simp [h]

abbrev sumMean (n : ℕ) (K : Finset Cell) (f : Cell → ℕ → ℝ) : ℝ :=
  triangularMean (shiftWidth (logReference n)) (fun s => ∑ k∈K,f k s)

/-- Each source point appears in exactly one summand. The signed
nonempty identity sum stays inside the shift mean. -/
theorem residue_mean_eq (n A B : ℕ) (terminal : ℕ → ℤ) (chart : Chart n)
    (large : 3 ≤ cutoff n) (choices : admissibleTerminal n terminal)
    (read : ChartSpec n terminal chart) :
    let W := shiftWidth (logReference n)
    let K := mainBoxes n terminal
    let box := fun k s => boxContributionAt n A B s boundary terminal k
    triangularMean W (fun s => residue n A B s terminal) =
      triangularMean W (fun s => PureMarkSupport1230.highContribution n A B s boundary terminal) +
      sumMean n (tinyBoxes n boundary terminal) box +
      sumMean n (wholeBoxes n boundary terminal) box +
      sumMean n (thinBoxes n terminal) box +
      sumMean n K (fun k s => headContribution n A B s boundary terminal k) +
      sumMean n K (fun k s => emptyIdentity n A B s terminal k (chart k s)) +
      sumMean n K (fun k s => nonemptyIdentity n A B s terminal k (chart k s)) +
      sumMean n K (fun k s => ShiftedWitnessedFoldPaid.contribution n A B s terminal k (chart k s)) := by
  intro W K box
  have splitBox (k : Cell) (hk : k∈K) (s : ℕ) :
      box k s = headContribution n A B s boundary terminal k +
        (emptyIdentity n A B s terminal k (chart k s) +
          nonemptyIdentity n A B s terminal k (chart k s)) +
        ShiftedWitnessedFoldPaid.contribution n A B s terminal k (chart k s) := by
    have nonunit : 0 < k.2 := (mem_filter.mp (mem_filter.mp hk).1).2.2
    exact (ShiftedLowSplit1230.box_eq_head_identity_fold large nonunit choices (chart k s)
      (read k s)).trans (by rw [identity_split])
  have main (s : ℕ) :
      (∑ k∈K,box k s) =
      (∑ k∈K,headContribution n A B s boundary terminal k) +
      ((∑ k∈K,emptyIdentity n A B s terminal k (chart k s)) +
        (∑ k∈K,nonemptyIdentity n A B s terminal k (chart k s))) +
      ∑ k∈K,ShiftedWitnessedFoldPaid.contribution n A B s terminal k (chart k s) := by
    simp only [←sum_add_distrib]
    exact sum_congr rfl fun k hk => splitBox k hk s
  have point (s : ℕ) :
      residue n A B s terminal =
      PureMarkSupport1230.highContribution n A B s boundary terminal +
        (((∑ k∈tinyBoxes n boundary terminal,box k s) +
         (∑ k∈wholeBoxes n boundary terminal,box k s)) +
         ((∑ k∈thinBoxes n terminal,box k s) + ∑ k∈K,box k s)) := by
    unfold residue
    rw [OccupiedSupport.remainder_split_at n A B s boundary terminal,
      ShiftedExceptional1230.low_eq_sum_boxes _ _ _ _ _ _ large]
    change _ + (∑ k∈OccupiedSupport.boxesAt n 0 boundary terminal,box k s) = _
    rw [ShiftedExceptional1230.sum_three_box_classes,sum_fourier_split]
    rfl
  simp only [point,main,mean_add]
  unfold sumMean
  ring

#print axioms exists_chart
#print axioms exists_chart_at
#print axioms empty_identity_physical
#print axioms residue_mean_eq

end
end OppermannP2.D9Ray1230Assembly
