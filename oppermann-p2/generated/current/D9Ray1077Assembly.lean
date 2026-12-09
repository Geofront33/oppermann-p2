import MarkedBoundarySplit
import ShiftedTiedFoldPaid
import WindowMassCount

/-! Reuse the .4444 comparison charts on the low marked columns selected
by the independent .4 threshold. -/

namespace OppermannP2.D9Ray1077Assembly

open Finset Real
open TentTailCount (reference logReference cutoff)
open LegendreP2.FullScore (Cell)
open LegendreP2
open D9Ray1230Assembly (Chart ChartSpec admissibleTerminal mainBoxes main_boxes_short
  main_boxes_covered sumMean)
open ShiftedExceptional1230 (boundary)
open MarkedBoundarySplit (lowBox lowBox_on_projections)
open ShiftedActualProjection (coefficientAt longCoordinatesAt shortCoordinatesAt
  witnessedColumnsAt sum_on_witnessed_columns_at)
open ShiftedTailTransport (tailRowsAt tailColsAt witnessedTailColsAt foldGroupOn payoffAt testsAt)
open ShiftedLowSplit1230 (headShortCoordinates partition_short)
open ShiftedWitnessedFoldPaid (tiedContributionOn witnessed_tied_folded_fee_at1077_subset)
open ShiftedWitnessedFoldMoments (piece_eq_tied_fold_split_on)
open ScoreSievePhysicalPackets (mark columnWord)
open ScoreSieveShiftedMass (triangularMean shiftWidth mean_add residue)
open TailHeight (height2 height2_log)
open PrefixCrossedMomentsAudit (dyad)
open private mean_sum from OppermannP2.Analytic.HeadTail.PrefixAssemblyAudit
open private short_read_at long_read_at from ShiftedTailTransport
open scoped Classical

noncomputable section

abbrev markBoundary : ℝ := 0.4

def lowColumns (n : ℕ) (columns : Finset ℕ) : Finset ℕ :=
  columns.filter (fun c => log (mark n c:ℝ) ≤ markBoundary*logReference n)

def witnessedLow (n : ℕ) (terminal : ℕ → ℤ) (k : Cell) : Finset ℕ :=
  lowColumns n (witnessedTailColsAt n boundary terminal k true)

def headLow (n A B s : ℕ) (terminal : ℕ → ℤ) (k : Cell) : ℝ :=
  ∑ m ∈ headShortCoordinates n boundary terminal k,
    ∑ c ∈ lowColumns n (longCoordinatesAt n boundary terminal k),
      coefficientAt n s boundary terminal (m,c)*ScoreSieveOddTent.discrepancy (B-A) A (m*c)

theorem witnessed_low_subset (n : ℕ) (terminal : ℕ → ℤ) (k : Cell) :
    witnessedLow n terminal k ⊆ witnessedTailColsAt n boundary terminal k true :=
  filter_subset _ _

/-- Low columns are filtered once. The shift scans, the coprimality
expansion, and the original set of candidate quotients are shared. -/
theorem low_box_eq_head_identity_fold {n A B : ℕ} (s : ℕ) {terminal : ℕ → ℤ} {k : Cell}
    (large : 3 ≤ cutoff n) (nonunit : 0 < k.2) (choices : admissibleTerminal n terminal)
    (chart : Chart n) (read : ChartSpec n terminal chart) :
    lowBox n A B s boundary markBoundary terminal k = headLow n A B s terminal k +
      foldGroupOn n A B s boundary terminal (chart k s) 1 (tailRowsAt n boundary terminal k)
        (witnessedLow n terminal k) +
      tiedContributionOn n A B s terminal k (chart k s) (witnessedLow n terminal k) := by
  let R := tailRowsAt n boundary terminal k
  let C := lowColumns n (longCoordinatesAt n boundary terminal k)
  let f (m c : ℕ) := coefficientAt n s boundary terminal (m,c)*ScoreSieveOddTent.discrepancy (B-A) A (m*c)
  have projection := sum_on_witnessed_columns_at (pay := fun m c => ScoreSieveOddTent.discrepancy (B-A) A (m*c))
    (OccupiedSupport.pairs_at_shift_mono (Nat.zero_le s))
    (show R ⊆ shortCoordinatesAt n boundary terminal k from filter_subset _ _)
    (show C ⊆ longCoordinatesAt n boundary terminal k from filter_subset _ _)
  have columnEq : C ∩ witnessedColumnsAt n boundary terminal k R = witnessedLow n terminal k := by
    ext c
    simp [R,C,witnessedLow,lowColumns,witnessedTailColsAt,tailColsAt]
    tauto
  have tail : (∑ m ∈ R, ∑ c ∈ C, f m c) = ∑ m ∈ R, ∑ c ∈ witnessedLow n terminal k, f m c := by
    rw [←columnEq]
    exact projection.symm
  obtain ⟨disjoint,cover⟩ := partition_short (terminal:=terminal) (b:=boundary) large nonunit
  rw [lowBox_on_projections,←cover,sum_union disjoint]
  change headLow n A B s terminal k + (∑ m ∈ R, ∑ c ∈ C, f m c) = _
  rw [tail,piece_eq_tied_fold_split_on (witnessed_low_subset n terminal k) large choices (chart k s) (read k s),
    tiedContributionOn,add_assoc]

abbrev radiusVolume (n A B : ℕ) : ℝ := (halfRadius (B-A):ℝ)*Volume.sieveVolume (cutoff n)

def identityLow (n A B s : ℕ) (terminal : ℕ → ℤ) (k : Cell) (chart : Chart n) : ℝ :=
  foldGroupOn n A B s boundary terminal (chart k s) 1 (tailRowsAt n boundary terminal k)
    (witnessedLow n terminal k)

theorem identity_low_split (n A B s : ℕ) (terminal : ℕ → ℤ) (k : Cell) (chart : Chart n) :
    let R := tailRowsAt n boundary terminal k
    let C := witnessedLow n terminal k
    identityLow n A B s terminal k chart =
      foldGroupOn n A B s boundary terminal (chart k s) 1 R (C.filter fun c => columnWord n c = []) +
      foldGroupOn n A B s boundary terminal (chart k s) 1 R (C.filter fun c => columnWord n c ≠ []) := by
  intro R C
  simp only [identityLow,foldGroupOn,HeadTailBoxKernel.divided_axis_identity,one_mul,←sum_add_distrib,sum_filter]
  apply sum_congr rfl
  intro m _
  exact sum_congr rfl fun c _ => by by_cases h : columnWord n c = [] <;> simp [h]

/-- The empty-middle identity has no shared ordinary factor. It may be
priced directly on the physical low marked columns. -/
theorem empty_low_physical {n A B s : ℕ} {terminal : ℕ → ℤ} {k : Cell}
    (large : 3 ≤ cutoff n) (chart : Chart n) (read : ChartSpec n terminal chart) :
    let R := tailRowsAt n boundary terminal k
    let C := (lowColumns n (tailColsAt n boundary terminal k true)).filter (fun c => columnWord n c = [])
    foldGroupOn n A B s boundary terminal (chart k s) 1 R
        ((witnessedLow n terminal k).filter fun c => columnWord n c = []) =
      ∑ m ∈ R, ∑ c ∈ C,
        coefficientAt n s boundary terminal (m,c)*ScoreSieveOddTent.discrepancy (B-A) A (m*c) := by
  intro R C
  have columnEq : ((witnessedLow n terminal k).filter fun c => columnWord n c = []) =
      C ∩ witnessedColumnsAt n boundary terminal k R := by
    ext c
    simp only [R,C,witnessedLow,lowColumns,witnessedTailColsAt,mem_inter,mem_filter]
    tauto
  have cs : C ⊆ tailColsAt n boundary terminal k true := (filter_subset _ _).trans (filter_subset _ _)
  have projection := sum_on_witnessed_columns_at (pay := fun m c => ScoreSieveOddTent.discrepancy (B-A) A (m*c))
    (OccupiedSupport.pairs_at_shift_mono (Nat.zero_le s))
    (show R ⊆ shortCoordinatesAt n boundary terminal k from filter_subset _ _)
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
  by_cases h : testsAt n s boundary terminal (chart k s) m c
  · rw [ite_eq_left h,ite_eq_left (And.intro cop h)]
  · rw [ite_eq_right h,ite_eq_right (fun pass : m.Coprime c ∧ _ => h pass.2),zero_mul]

def otherBoxes (n : ℕ) (terminal : ℕ → ℤ) : Finset Cell :=
  OccupiedSupport.boxesAt n 0 boundary terminal \ mainBoxes n terminal

structure SpatialPrices (n A B : ℕ) (terminal : ℕ → ℤ) (chart : Chart n)
    (pureFee otherFee headFee identityFee : ℝ) : Prop where
  pure : |triangularMean (shiftWidth (logReference n))
      (fun s => PureMarkSupport1230.highContribution n A B s markBoundary terminal)| ≤
    pureFee*radiusVolume n A B
  other : |sumMean n (otherBoxes n terminal) (fun k s => lowBox n A B s boundary markBoundary terminal k)| ≤
    otherFee*radiusVolume n A B
  head : |sumMean n (mainBoxes n terminal) (fun k s => headLow n A B s terminal k)| ≤
    headFee*radiusVolume n A B
  identity : |sumMean n (mainBoxes n terminal) (fun k s => identityLow n A B s terminal k chart)| ≤
    identityFee*radiusVolume n A B

/-- The four inputs are the remaining analytic prices. The nonidentity
part is already bounded at every height on the filtered actual columns. -/
theorem fixed_terminal_bound {n A B : ℕ} {terminal : ℕ → ℤ} {chart : Chart n}
    {pureFee otherFee headFee identityFee : ℝ} (theta : LegendreP2.DyadicPrimeMass.Theta4)
    (hn : 2 ≤ n) (ha : n^2 ≤ A) (hab : A ≤ B) (hb : B ≤ n^2+2*n) (wide : 2 ≤ B-A)
    (height : 1077 ≤ height2 n) (large : 3 ≤ cutoff n)
    (radius : 0.4949*dyad (height2 n/2) ≤ (halfRadius (B-A):ℝ))
    (volume : 0.56/((31/250:ℝ)*logReference n) ≤ Volume.sieveVolume (cutoff n))
    (choices : admissibleTerminal n terminal) (read : ChartSpec n terminal chart)
    (prices : SpatialPrices n A B terminal chart pureFee otherFee headFee identityFee) :
    |triangularMean (shiftWidth (logReference n)) (fun s => residue n A B s terminal)| ≤
      (pureFee+otherFee+headFee+identityFee+0.000369)*radiusVolume n A B := by
  let K := mainBoxes n terminal
  let W := shiftWidth (logReference n)
  let box (k : Cell) (s : ℕ) := lowBox n A B s boundary markBoundary terminal k
  let fold (k : Cell) (s : ℕ) := tiedContributionOn n A B s terminal k (chart k s) (witnessedLow n terminal k)
  have hL := mul_le_mul_of_nonneg_right height (log_nonneg (by norm_num : (1:ℝ)≤2))
  rw [height2_log] at hL
  have posL : 0 < logReference n := by linarith only [hL,Real.log_two_gt_d9]
  have point (s : ℕ) : residue n A B s terminal =
      PureMarkSupport1230.highContribution n A B s markBoundary terminal +
        (∑ k ∈ otherBoxes n terminal, box k s) +
        (∑ k ∈ K, headLow n A B s terminal k) +
        (∑ k ∈ K, identityLow n A B s terminal k chart) + ∑ k ∈ K, fold k s := by
    have split := MarkedBoundarySplit.residue_eq_pure_add_low_boxes n A B s boundary markBoundary terminal
      posL.le (by norm_num [boundary,markBoundary]) large
    have cover : K ⊆ OccupiedSupport.boxesAt n 0 boundary terminal := main_boxes_covered
    have join := sum_sdiff (f:=fun k => box k s) cover
    change residue n A B s terminal = _ + ∑ k ∈ OccupiedSupport.boxesAt n 0 boundary terminal,box k s at split
    rw [split,←join]
    have partition : (∑ k ∈ K, box k s) =
        (∑ k ∈ K, headLow n A B s terminal k) +
        (∑ k ∈ K, identityLow n A B s terminal k chart) + ∑ k ∈ K, fold k s := by
      rw [←sum_add_distrib,←sum_add_distrib]
      exact sum_congr rfl fun k hk => low_box_eq_head_identity_fold s large
        (by have short := main_boxes_short hk; omega) choices chart read
    rw [partition]
    unfold otherBoxes
    ring
  have absolute_fold : |sumMean n K fold| ≤ 0.000369*radiusVolume n A B := by
    have bound := witnessed_tied_folded_fee_at1077_subset theta hn ha hab hb wide height large
      (by positivity : 0 < reference n) choices radius K main_boxes_covered chart (witnessedLow n terminal)
      (fun k _ => witnessed_low_subset n terminal k)
    calc
      _ ≤ ∑ k ∈ K, |triangularMean W (fold k)| := by
        unfold sumMean
        rw [mean_sum]
        exact abs_sum_le_sum_abs _ _
      _ ≤ ((halfRadius (B-A):ℝ)/logReference n)*(0.000369*0.56/(31/250)) := bound
      _ = 0.000369*((halfRadius (B-A):ℝ)*(0.56/((31/250:ℝ)*logReference n))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left volume (Nat.cast_nonneg _)) (by norm_num)
  have add_prices {x y a b : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ b) : |x+y| ≤ a+b :=
    (abs_add_le _ _).trans (add_le_add hx hy)
  rw [show (fun s => residue n A B s terminal) = _ from funext point]
  simp only [mean_add]
  exact (add_prices (add_prices (add_prices (add_prices prices.pure prices.other) prices.head)
    prices.identity) absolute_fold).trans_eq (by ring)

theorem rough_count_from_spatial {n A B : ℕ} (theta : LegendreP2.DyadicPrimeMass.Theta4)
    (hn : 2 ≤ n) (ha : n^2 ≤ A) (hab : A < B) (hb : B ≤ n^2+2*n)
    (height : 1077 ≤ height2 n) (length : 0.99*sqrt (reference n) ≤ ((B-A:ℕ):ℝ))
    (spatial : -((halfRadius (B-A):ℝ)*Volume.sieveVolume (cutoff n)*0.006767) ≤
      triangularMean (shiftWidth (logReference n)) (fun s => ScoreSieveAverage.average EulerScoreLaw.law
        (ScoreSieveFirstLayer.primesBelow (cutoff n)) (residue n A B s))) :
    ((B-A:ℕ):ℝ)/(12000*logReference n) <
      (((Ioo A B).filter (fun m => IsP2 m ∧ ∀ p : ℕ, p.Prime → p ∣ m → cutoff n ≤ p)).card:ℝ) := by
  have L := mul_le_mul_of_nonneg_right height (log_nonneg (by norm_num : (1:ℝ)≤2))
  rw [height2_log] at L
  have at600 : 600 ≤ logReference n := by linarith only [L,Real.log_two_gt_d9]
  exact WindowMassCount.rough_count_from_spatial_with_main theta hn ha hab hb at600 length
    (ShiftedMainAt968.shifted_main_at_1077 theta height).le spatial (by norm_num) (by norm_num)

theorem rough_count_from_prices {n A B : ℕ} (theta : LegendreP2.DyadicPrimeMass.Theta4)
    (hn : 2 ≤ n) (ha : n^2 ≤ A) (hab : A < B) (hb : B ≤ n^2+2*n)
    (height : 1077 ≤ height2 n) (length : 0.99*sqrt (reference n) ≤ ((B-A:ℕ):ℝ))
    (prices : 2 ≤ B-A → 3 ≤ cutoff n → 0.4949*dyad (height2 n/2) ≤ (halfRadius (B-A):ℝ) →
      0.56/((31/250:ℝ)*logReference n) ≤ Volume.sieveVolume (cutoff n) →
      ∀ terminal, admissibleTerminal n terminal → ∃ chart : Chart n, ChartSpec n terminal chart ∧
        SpatialPrices n A B terminal chart 0.000073 0.000000000001 0.000239 0.006085) :
    ((B-A:ℕ):ℝ)/(12000*logReference n) <
      (((Ioo A B).filter (fun m => IsP2 m ∧ ∀ p : ℕ, p.Prime → p ∣ m → cutoff n ≤ p)).card:ℝ) := by
  have L := mul_le_mul_of_nonneg_right height (log_nonneg (by norm_num : (1:ℝ)≤2))
  rw [height2_log] at L
  have at600 : 600 ≤ logReference n := by linarith only [L,Real.log_two_gt_d9]
  have at124 : 124 ≤ logReference n := by linarith only [at600]
  obtain ⟨xp,wide,_,_,radius⟩ := ShiftedWindowAt968.window_parameters_600 hn ha hab.le hb at600 length
  have large : 3 ≤ cutoff n := by
    have raw : (3:ℝ) ≤ (31/250:ℝ)*logReference n+1 := by linarith only [at600]
    exact raw.trans (add_one_le_exp _)
  have volume : (0.56:ℝ)/((31/250:ℝ)*logReference n) ≤ Volume.sieveVolume (cutoff n) := by
    apply (div_le_iff₀ (by positivity : (0:ℝ)<(31/250:ℝ)*logReference n)).mpr
    convert (ShiftedAddresses.volume_lower theta at124).le using 1
    norm_num
  have radiusDyad : 0.4949*dyad (height2 n/2) ≤ (halfRadius (B-A):ℝ) := by
    have root : sqrt (reference n) = dyad (height2 n/2) := by
      unfold dyad
      rw [sqrt_eq_rpow,rpow_def_of_pos xp,rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
      change exp (logReference n*(1/2:ℝ)) = exp (log 2*(height2 n/2))
      rw [←height2_log n]
      congr 1
      ring
    rwa [←root]
  have space := LoweredThresholdBridge1398.spatial_of_scores (n:=n) (A:=A) (B:=B) (fee:=0.006767) (by
    intro terminal choices
    obtain ⟨chart,read,paid⟩ := prices wide large radiusDyad volume terminal choices
    have bound := fixed_terminal_bound theta hn ha hab.le hb wide height large radiusDyad volume choices read paid
    have nonneg : 0 ≤ radiusVolume n A B :=
      mul_nonneg (Nat.cast_nonneg _) (Volume.sieveVolume_pos _).le
    exact bound.trans ((mul_le_mul_of_nonneg_right (by norm_num) nonneg).trans_eq (mul_comm _ _)))
  exact rough_count_from_spatial theta hn ha hab hb height length (abs_le.mp space).1

#print axioms low_box_eq_head_identity_fold
#print axioms identity_low_split
#print axioms empty_low_physical
#print axioms fixed_terminal_bound
#print axioms rough_count_from_prices

end
end OppermannP2.D9Ray1077Assembly
