import ShiftedActualProjection
import OppermannP2.Analytic.HeadTail.HeadTailBoxKernelAudit
import OppermannP2.Analytic.HeadTail.HeadTailDisjointAudit
import OppermannP2.Analytic.HeadTail.HeadTailKernelEnergyAudit
import ShiftedPhysicalCuts
import ShiftedAddressesFromVolume
import LocalComparisonWindows

/-! Exact tail lane on the zero-shift projections, with one chart per
physical column and disjoint mark/parity groups on the long axis. -/

namespace OppermannP2.ShiftedTailTransport

open Finset Real
open TentTailCount (reference logReference cutoff)
open LegendreP2.FullScore (Cell)
open LegendreP2.Comparison
open EulerScoreLaw (law)
open ScoreSievePhysicalAxes ScoreSievePhysicalPackets ScoreSievePhysical
open ScoreSieveShiftedAssembly ScoreSieveCoprime ScoreSieveWordMasks
open ScoreSievePhysicalFootprint (log2_box)
open HeadTailAddresses (keyLimit addressSize addressLimit residualLeft residualRight)
open HeadTailPhysicalCuts (columnMode columnLevel suffixMode)
open HeadTailFoldWheel HeadTailFoldTransport
open ShiftedAddresses (addressLimit_eq ordinary_keys residual_addresses ordinary_keys_of_volume volume_lower)
open ShiftedPhysicalCuts (tail_column_at empty_column_at)
open ShiftedActualProjection HeadTailBoxKernel
open HeadTailDisjointAudit (modeWeight)
open scoped Classical

noncomputable section

def tailRowsAt (n : ℕ) (boundary : ℝ) (terminal : ℕ → ℤ) (k : Cell) : Finset ℕ :=
  (shortCoordinatesAt n boundary terminal k).filter fun m =>
    ∃ p q rest, rowWord m = p :: q :: rest

def tailColsAt (n : ℕ) (boundary : ℝ) (terminal : ℕ → ℤ) (k : Cell) (includeEmpty : Bool) : Finset ℕ :=
  (longCoordinatesAt n boundary terminal k).filter fun c => includeEmpty = true ∨ columnWord n c ≠ []

def witnessedTailColsAt (n : ℕ) (boundary : ℝ) (terminal : ℕ → ℤ) (k : Cell)
    (includeEmpty : Bool) : Finset ℕ :=
  tailColsAt n boundary terminal k includeEmpty ∩
    witnessedColumnsAt n boundary terminal k (tailRowsAt n boundary terminal k)

def tailRows (n : ℕ) (terminal : ℕ → ℤ) (k : Cell) : Finset ℕ :=
  (shortCoordinates n terminal k).filter fun m =>
    ∃ p q rest, rowWord m = p :: q :: rest

def tailCols (n : ℕ) (terminal : ℕ → ℤ) (k : Cell) (includeEmpty : Bool := false) : Finset ℕ :=
  (longCoordinates n terminal k).filter fun c => includeEmpty = true ∨ columnWord n c ≠ []

def witnessedTailCols (n : ℕ) (terminal : ℕ → ℤ) (k : Cell) (includeEmpty : Bool) : Finset ℕ :=
  tailCols n terminal k includeEmpty ∩ witnessedColumns n terminal k (tailRows n terminal k)

@[simp] theorem tailCols_all (n : ℕ) (terminal : ℕ → ℤ) (k : Cell) :
    tailCols n terminal k true = longCoordinates n terminal k := by
  simp [tailCols]

def label (n c : ℕ) : Bool × Bool := (columnMode n c, suffixMode n c)

def groupedCols (n : ℕ) (terminal : ℕ → ℤ) (k : Cell) (g : Bool × Bool)
    (includeEmpty : Bool := false) : Finset ℕ :=
  (tailCols n terminal k includeEmpty).filter fun c => label n c = g

def headPrime (m : ℕ) : ℕ := (rowWord m).headD 1
def pivotPrime (m : ℕ) : ℕ := ((rowWord m).drop 1).headD 1

private theorem point_read_at {n : ℕ} {terminal : ℕ → ℤ} {k x : Cell} {boundary : ℝ}
    (large : 3 ≤ cutoff n) (hx : x ∈ pointsAt n 0 boundary terminal k) :
    rowOK n x.1 ∧ columnOK x.2 ∧ mark n x.2 ∈ allMarks (reference n) ∧ Odd x.1 ∧ Odd x.2 := by
  obtain ⟨inside,_⟩ := mem_filter.mp hx
  obtain ⟨a,ha,rfl⟩ := mem_image.mp inside
  have sa := (mem_filter.mp ha).1
  have admit := admissible_at large sa
  have primes := ordinarySet_primes (reference n)
  obtain ⟨rs,cs⟩ := encoded_squarefree admit primes
  obtain ⟨ro,co⟩ := encoded_odd admit (ordinarySet_odd _)
  have decodeEq := decode_encode admit primes
  have short : (encode a).1.primeFactors = a.2.1 := congrArg (fun z : MarkedAxes => z.2.1) decodeEq
  have long : mark n (encode a).2 = a.1 := congrArg Prod.fst decodeEq
  have legal := (mem_supportAt.mp sa).1
  refine ⟨⟨Nat.pos_of_ne_zero rs.ne_zero,rs,?_⟩, ⟨Nat.pos_of_ne_zero cs.ne_zero,cs⟩,long ▸ legal,ro,co⟩
  rw [short]
  exact admit.1

private theorem short_read_at {n m : ℕ} {terminal : ℕ → ℤ} {k : Cell} {boundary : ℝ}
    (large : 3 ≤ cutoff n) (hm : m ∈ tailRowsAt n boundary terminal k) :
    rowOK n m ∧ m ∈ Ico (2^k.2) (2*(2^k.2)) ∧ Odd m ∧
      ∃ rest, rowWord m = headPrime m :: pivotPrime m :: rest := by
  obtain ⟨short,p,q,rest,word⟩ := mem_filter.mp hm
  obtain ⟨x,hx,rfl⟩ := mem_image.mp short
  obtain ⟨rv,_,_,odd,_⟩ := point_read_at large hx
  have dyad := congrArg Prod.snd (mem_filter.mp hx).2
  have win := (Nat.log2_eq_iff rv.1.ne').mp dyad
  refine ⟨rv,mem_Ico.mpr ⟨win.1,by simpa only [pow_succ,Nat.mul_comm] using win.2⟩,odd,rest,?_⟩
  simp [headPrime,pivotPrime,word]

private theorem long_read_at {n c : ℕ} {terminal : ℕ → ℤ} {k : Cell} {boundary : ℝ}
    {includeEmpty : Bool}
    (large : 3 ≤ cutoff n) (hc : c ∈ tailColsAt n boundary terminal k includeEmpty) :
    columnOK c ∧ mark n c ∈ allMarks (reference n) ∧
      c ∈ Ico (2^k.1) (2*(2^k.1)) ∧ Odd c ∧ (includeEmpty = true ∨ columnWord n c ≠ []) := by
  obtain ⟨long,middle⟩ := mem_filter.mp hc
  obtain ⟨x,hx,rfl⟩ := mem_image.mp long
  obtain ⟨_,cv,legal,_,odd⟩ := point_read_at large hx
  have dyad := congrArg Prod.fst (mem_filter.mp hx).2
  have win := (Nat.log2_eq_iff cv.1.ne').mp dyad
  exact ⟨cv,legal,mem_Ico.mpr ⟨win.1,by simpa only [pow_succ,Nat.mul_comm] using win.2⟩,odd,middle⟩

private theorem point_read {n : ℕ} {terminal : ℕ → ℤ} {k x : Cell}
    (large : 3 ≤ cutoff n) (hx : x ∈ points n 0 terminal k) :
    rowOK n x.1 ∧ columnOK x.2 ∧ mark n x.2 ∈ allMarks (reference n) ∧ Odd x.1 ∧ Odd x.2 :=
  point_read_at (boundary:=OccupiedSupport.longFraction) large hx

private theorem short_read {n m : ℕ} {terminal : ℕ → ℤ} {k : Cell}
    (large : 3 ≤ cutoff n) (hm : m ∈ tailRows n terminal k) :
    rowOK n m ∧ m ∈ Ico (2^k.2) (2*(2^k.2)) ∧ Odd m ∧
      ∃ rest, rowWord m = headPrime m :: pivotPrime m :: rest :=
  short_read_at (boundary:=OccupiedSupport.longFraction) large hm

private theorem long_read {n c : ℕ} {terminal : ℕ → ℤ} {k : Cell}
    {includeEmpty : Bool}
    (large : 3 ≤ cutoff n) (hc : c ∈ tailCols n terminal k includeEmpty) :
    columnOK c ∧ mark n c ∈ allMarks (reference n) ∧
      c ∈ Ico (2^k.1) (2*(2^k.1)) ∧ Odd c ∧ (includeEmpty = true ∨ columnWord n c ≠ []) :=
  long_read_at (boundary:=OccupiedSupport.longFraction) large hc

theorem short_box {n : ℕ} {terminal : ℕ → ℤ} {k : Cell} (large : 3 ≤ cutoff n) :
    tailRows n terminal k ⊆ Ico (2^k.2) (2*(2^k.2)) :=
  fun _ h => (short_read large h).2.1

theorem short_odd {n : ℕ} {terminal : ℕ → ℤ} {k : Cell} (large : 3 ≤ cutoff n) :
    ∀ m ∈ tailRows n terminal k, Odd m :=
  fun _ h => (short_read large h).2.2.1

theorem long_box {n : ℕ} {terminal : ℕ → ℤ} {k : Cell} {includeEmpty : Bool} (large : 3 ≤ cutoff n) :
    tailCols n terminal k includeEmpty ⊆ Ico (2^k.1) (2*(2^k.1)) :=
  fun _ h => (long_read large h).2.2.1

theorem long_odd {n : ℕ} {terminal : ℕ → ℤ} {k : Cell} {includeEmpty : Bool} (large : 3 ≤ cutoff n) :
    ∀ c ∈ tailCols n terminal k includeEmpty, Odd c :=
  fun _ h => (long_read large h).2.2.2.1

structure Cuts (n : ℕ) (includeEmpty : Bool := false) where
  upper : ℕ → ℕ
  lower : ℕ → ℕ
  upperFit : ∀ c, upper c < addressLimit n
  lowerFit : ∀ c, lower c < addressLimit n

def columnGuardAt (n : ℕ) (boundary : ℝ) (c : ℕ) : Prop :=
  mark n c ∈ allMarks (reference n) ∧
    HeadTailLowCuts.fits (log (mark n c:ℝ)) (boundary*logReference n) (columnWord n c)

def columnGuard (n c : ℕ) : Prop :=
  mark n c ∈ allMarks (reference n) ∧
    HeadTailLowCuts.fits (log (mark n c:ℝ)) (0.4459*logReference n) (columnWord n c)

/-- The empty middle has strict sentinel cuts on both sides. -/
def endKey (n : ℕ) (terminal : ℕ → ℤ) (c : ℕ) : ℕ :=
  if columnWord n c = [] then keyLimit n else botKey n terminal c

def orderWeight (n : ℕ) (terminal : ℕ → ℤ) (m c : ℕ) : ℂ :=
  if columnWord n c = [] then 1 else tailOrderWeight n terminal m c

def pairTest (n s : ℕ) (terminal : ℕ → ℤ) (U L m c : ℕ) : Prop :=
    (topKey n terminal c ≤ actualKey terminal (headPrime m) ∧
      actualKey terminal (headPrime m) < U) ∧
    (L ≤ actualKey terminal (pivotPrime m) ∧
      actualKey terminal (pivotPrime m) < endKey n terminal c + 1) ∧
    residualLeft n terminal (suffixMode n c) (headPrime m) ((rowWord m).drop 1) <
      residualRight n (columnLevel n s c) (columnWord n c)

abbrev columnTestAt (n s : ℕ) (boundary : ℝ) (terminal : ℕ → ℤ) (U L m c : ℕ) : Prop :=
  columnGuardAt n boundary c ∧ pairTest n s terminal U L m c

abbrev testsAt (n s : ℕ) (boundary : ℝ) (terminal : ℕ → ℤ) {includeEmpty : Bool}
    (C : Cuts n includeEmpty) (m c : ℕ) : Prop :=
  columnTestAt n s boundary terminal (C.upper c) (C.lower c) m c

abbrev testAt (n s : ℕ) (terminal : ℕ → ℤ) (U L m c : ℕ) : Prop :=
  columnGuard n c ∧ pairTest n s terminal U L m c

abbrev tests (n s : ℕ) (terminal : ℕ → ℤ) {includeEmpty : Bool} (C : Cuts n includeEmpty) (m c : ℕ) : Prop :=
  testAt n s terminal (C.upper c) (C.lower c) m c

def payoffAt (n A B s : ℕ) (boundary : ℝ) (terminal : ℕ → ℤ) {includeEmpty : Bool} (C : Cuts n includeEmpty) (m c : ℕ) : ℝ :=
  if testsAt n s boundary terminal C m c then
    HeadTailCoefficient.signedAxes n m c * (orderWeight n terminal m c).re *
      ScoreSieveOddTent.discrepancy (B-A) A (m*c)
  else 0

def pieceAt (n A B s : ℕ) (boundary : ℝ) (terminal : ℕ → ℤ) (k : Cell) (includeEmpty : Bool := false) : ℝ :=
  ∑ m ∈ tailRowsAt n boundary terminal k, ∑ c ∈ tailColsAt n boundary terminal k includeEmpty,
    coefficientAt n s boundary terminal (m,c) * ScoreSieveOddTent.discrepancy (B-A) A (m*c)

def payoff (n A B s : ℕ) (terminal : ℕ → ℤ) {includeEmpty : Bool} (C : Cuts n includeEmpty) (m c : ℕ) : ℝ :=
  if tests n s terminal C m c then
    HeadTailCoefficient.signedAxes n m c * (orderWeight n terminal m c).re *
      ScoreSieveOddTent.discrepancy (B-A) A (m*c)
  else 0

def piece (n A B s : ℕ) (terminal : ℕ → ℤ) (k : Cell) (includeEmpty : Bool := false) : ℝ :=
  ∑ m ∈ tailRows n terminal k, ∑ c ∈ tailCols n terminal k includeEmpty,
    coefficient n s terminal (m,c) * ScoreSieveOddTent.discrepancy (B-A) A (m*c)

/-- The local intervals extend to total maps with bounded sentinels.
Each physical column is classified once, before any folding or grouping. -/
theorem uniform_cuts_at {n s : ℕ} {terminal : ℕ → ℤ} {k : Cell} {boundary : ℝ}
    {includeEmpty : Bool}
    (theta : LegendreP2.DyadicPrimeMass.Theta4)
    (height : 124 ≤ logReference n) (cap : boundary ≤ 0.467) (large : 3 ≤ cutoff n)
    (choices : ∀ p ∈ ordinarySet (reference n), ∃ w > 0, (terminal p,w) ∈ law p) :
    ∃ C : Cuts n includeEmpty, ∀ m ∈ tailRowsAt n boundary terminal k, ∀ c ∈ tailColsAt n boundary terminal k includeEmpty,
      coefficientAt n s boundary terminal (m,c) =
        if m.Coprime c ∧ testsAt n s boundary terminal C m c then
          HeadTailCoefficient.signedAxes n m c * (orderWeight n terminal m c).re else 0 := by
  have positive : 0 < addressLimit n := Nat.ceil_pos.mpr (by unfold addressSize; linarith only [height])
  have pick (c : ℕ) : ∃ U < addressLimit n, ∃ L < addressLimit n,
      ∀ m ∈ tailRowsAt n boundary terminal k, c ∈ tailColsAt n boundary terminal k includeEmpty →
        coefficientAt n s boundary terminal (m,c) =
        if m.Coprime c ∧ columnTestAt n s boundary terminal U L m c then
          HeadTailCoefficient.signedAxes n m c * (orderWeight n terminal m c).re else 0 := by
    by_cases hc : c ∈ tailColsAt n boundary terminal k includeEmpty
    · obtain ⟨cv,legal,_,_,middle⟩ := long_read_at large hc
      have pos : 1 ≤ mark n c := by
        rcases mem_insert.mp legal with unit|marked
        · simp [unit]
        · exact (mem_markedPrimes.mp marked).1.one_lt.le
      have low := long_is_low_at large (mem_filter.mp hc).1
      by_cases empty : columnWord n c = []
      · obtain ⟨U,UF,L,LF,read⟩ := empty_column_at (s:=s) (b:=boundary)
          theta height cap large choices cv pos low empty
        refine ⟨U,UF,L,LF,fun m hm _ => ?_⟩
        obtain ⟨rv,_,_,rest,word⟩ := short_read_at large hm
        have cop : m.Coprime c := by
          by_contra hc
          have hg : 1 < m.gcd c := by
            have gp := Nat.gcd_pos_of_pos_left c rv.1
            change m.gcd c ≠ 1 at hc
            omega
          obtain ⟨p,_,hp⟩ := shared_prime hg rv cv.1 (Nat.gcd_dvd_left m c) (Nat.gcd_dvd_right m c)
          simp [empty] at hp
        rw [coefficient_of_low_column_at large low]
        trans (if columnTestAt n s boundary terminal U L m c then
          HeadTailCoefficient.signedAxes n m c * (orderWeight n terminal m c).re else 0)
        · simpa [columnTestAt,pairTest,columnGuardAt,topKey,top,word,orderWeight,endKey,empty,and_assoc] using
            read m (headPrime m) (pivotPrime m) rest rv word
        · exact if_congr (and_iff_right cop).symm rfl rfl
      · obtain ⟨U,UF,L,LF,read⟩ := tail_column_at (s:=s) (b:=boundary) theta height cap large choices cv pos low empty
        refine ⟨U,UF,L,LF,fun m hm _ => ?_⟩
        obtain ⟨rv,_,_,rest,word⟩ := short_read_at large hm
        rw [coefficient_of_low_column_at large low]
        simpa only [columnTestAt,pairTest,columnGuardAt,endKey,orderWeight,ite_eq_right empty,topKey,botKey,
          word,List.drop_succ_cons,List.drop_zero,and_assoc] using read m (headPrime m) (pivotPrime m) rest rv word
    · exact ⟨0,positive,0,positive,fun _ _ h => (hc h).elim⟩
  choose U UF L LF facts using pick
  refine ⟨⟨U,L,UF,LF⟩,fun m hm c hc => ?_⟩
  exact facts c m hm hc

theorem uniform_cuts {n s : ℕ} {terminal : ℕ → ℤ} {k : Cell}
    {includeEmpty : Bool}
    (theta : LegendreP2.DyadicPrimeMass.Theta4)
    (height : 968 ≤ logReference n) (large : 3 ≤ cutoff n)
    (choices : ∀ p ∈ ordinarySet (reference n), ∃ w > 0, (terminal p,w) ∈ law p) :
    ∃ C : Cuts n includeEmpty, ∀ m ∈ tailRows n terminal k, ∀ c ∈ tailCols n terminal k includeEmpty,
      coefficient n s terminal (m,c) =
        if m.Coprime c ∧ tests n s terminal C m c then
          HeadTailCoefficient.signedAxes n m c * (orderWeight n terminal m c).re else 0 :=
  uniform_cuts_at (boundary:=OccupiedSupport.longFraction) theta (by linarith only [height])
    (by norm_num [OccupiedSupport.longFraction]) large choices

/-- Coprimality is the only remaining nonseparated arithmetic condition
on the actual tail lane. It expands over the eligible wheel. -/
private theorem piece_eq_folded_on_at {n A B s : ℕ} {terminal : ℕ → ℤ} {k : Cell} {boundary : ℝ}
    {includeEmpty : Bool} {columns : Finset ℕ}
    (subset : columns ⊆ tailColsAt n boundary terminal k includeEmpty)
    (large : 3 ≤ cutoff n)
    (choices : ∀ p ∈ ordinarySet (reference n), ∃ w > 0, (terminal p,w) ∈ law p)
    (C : Cuts n includeEmpty)
    (read : ∀ m ∈ tailRowsAt n boundary terminal k, ∀ c ∈ tailColsAt n boundary terminal k includeEmpty,
      coefficientAt n s boundary terminal (m,c) =
        if m.Coprime c ∧ testsAt n s boundary terminal C m c then
          HeadTailCoefficient.signedAxes n m c * (orderWeight n terminal m c).re else 0) :
    (∑ m ∈ tailRowsAt n boundary terminal k, ∑ c ∈ columns,
      coefficientAt n s boundary terminal (m,c) * ScoreSieveOddTent.discrepancy (B-A) A (m*c)) =
      ∑ e ∈ (range (2*2^k.2+1)).filter eligible, (ArithmeticFunction.moebius e:ℝ) *
        ∑ a ∈ dividedAxis (tailRowsAt n boundary terminal k) e,
          ∑ b ∈ dividedAxis columns e, payoffAt n A B s boundary terminal C (e*a) (e*b) := by
  have exactPair (m : ℕ) (hm : m ∈ tailRowsAt n boundary terminal k) (c : ℕ) (hc : c ∈ columns) :
      coefficientAt n s boundary terminal (m,c)*ScoreSieveOddTent.discrepancy (B-A) A (m*c) =
        if m.Coprime c then payoffAt n A B s boundary terminal C m c else 0 := by
    rw [read m hm c (subset hc)]
    unfold payoffAt
    by_cases cop : m.Coprime c
    · rw [ite_eq_left cop]
      by_cases gate : testsAt n s boundary terminal C m c
      · rw [ite_eq_left (And.intro cop gate),ite_eq_left gate]
      · rw [ite_eq_right (fun h => gate h.2),ite_eq_right gate,zero_mul]
    · rw [ite_eq_right (fun h => cop h.1),ite_eq_right cop,zero_mul]
  have part := sum_congr (s₁:=tailRowsAt n boundary terminal k) rfl (fun m hm =>
    sum_congr (s₁:=columns) rfl (exactPair m hm))
  refine part.trans (sum_folded (terminal:=terminal) _ _ _ (fun m hm =>
    ⟨(short_read_at large hm).1.1, (mem_Ico.mp ((short_read_at large hm).2.1)).2.le⟩) (payoffAt n A B s boundary terminal C) ?_)
  intro m hm c hc nz
  have rv := (short_read_at large hm).1
  have cp := (long_read_at large (subset hc)).1.1
  by_cases empty : columnWord n c = []
  · exact empty_column_common_keys rv cp empty
  · exact tail_common_keys rv cp choices (fun zero => nz (by simp [payoffAt,orderWeight,empty,zero]))

theorem piece_eq_witnessed_folds_at {n A B s : ℕ} {terminal : ℕ → ℤ} {k : Cell} {boundary : ℝ}
    {includeEmpty : Bool}
    (mono : OccupiedSupport.pairsAt n s boundary terminal ⊆ OccupiedSupport.pairsAt n 0 boundary terminal)
    (large : 3 ≤ cutoff n)
    (choices : ∀ p ∈ ordinarySet (reference n), ∃ w > 0, (terminal p,w) ∈ law p)
    (C : Cuts n includeEmpty)
    (read : ∀ m ∈ tailRowsAt n boundary terminal k, ∀ c ∈ tailColsAt n boundary terminal k includeEmpty,
      coefficientAt n s boundary terminal (m,c) =
        if m.Coprime c ∧ testsAt n s boundary terminal C m c then
          HeadTailCoefficient.signedAxes n m c * (orderWeight n terminal m c).re else 0) :
    pieceAt n A B s boundary terminal k includeEmpty =
      ∑ e ∈ (range (2*2^k.2+1)).filter eligible, (ArithmeticFunction.moebius e:ℝ) *
        ∑ a ∈ dividedAxis (tailRowsAt n boundary terminal k) e,
          ∑ b ∈ dividedAxis (witnessedTailColsAt n boundary terminal k includeEmpty) e,
            payoffAt n A B s boundary terminal C (e*a) (e*b) := by
  have exactProjection := sum_on_witnessed_columns_at
    (pay := fun m c => ScoreSieveOddTent.discrepancy (B-A) A (m*c)) mono
    (show tailRowsAt n boundary terminal k ⊆ shortCoordinatesAt n boundary terminal k from filter_subset _ _)
    (show tailColsAt n boundary terminal k includeEmpty ⊆ longCoordinatesAt n boundary terminal k from filter_subset _ _)
  unfold pieceAt
  rw [← exactProjection]
  exact piece_eq_folded_on_at inter_subset_left large choices C read

theorem piece_eq_folded {n A B s : ℕ} {terminal : ℕ → ℤ} {k : Cell}
    {includeEmpty : Bool}
    (large : 3 ≤ cutoff n)
    (choices : ∀ p ∈ ordinarySet (reference n), ∃ w > 0, (terminal p,w) ∈ law p)
    (C : Cuts n includeEmpty)
    (read : ∀ m ∈ tailRows n terminal k, ∀ c ∈ tailCols n terminal k includeEmpty,
      coefficient n s terminal (m,c) =
        if m.Coprime c ∧ tests n s terminal C m c then
          HeadTailCoefficient.signedAxes n m c * (orderWeight n terminal m c).re else 0) :
    piece n A B s terminal k includeEmpty =
      ∑ e ∈ (range (2*2^k.2+1)).filter eligible, (ArithmeticFunction.moebius e:ℝ) *
        ∑ a ∈ dividedAxis (tailRows n terminal k) e,
          ∑ b ∈ dividedAxis (tailCols n terminal k includeEmpty) e, payoff n A B s terminal C (e*a) (e*b) :=
  piece_eq_folded_on_at (boundary:=OccupiedSupport.longFraction) (Subset.refl _) large choices C read

theorem piece_eq_witnessed_folds {n A B s : ℕ} {terminal : ℕ → ℤ} {k : Cell}
    {includeEmpty : Bool}
    (mono : OccupiedSupport.pairs n s terminal ⊆ OccupiedSupport.pairs n 0 terminal)
    (large : 3 ≤ cutoff n)
    (choices : ∀ p ∈ ordinarySet (reference n), ∃ w > 0, (terminal p,w) ∈ law p)
    (C : Cuts n includeEmpty)
    (read : ∀ m ∈ tailRows n terminal k, ∀ c ∈ tailCols n terminal k includeEmpty,
      coefficient n s terminal (m,c) =
        if m.Coprime c ∧ tests n s terminal C m c then
          HeadTailCoefficient.signedAxes n m c * (orderWeight n terminal m c).re else 0) :
    piece n A B s terminal k includeEmpty =
      ∑ e ∈ (range (2*2^k.2+1)).filter eligible, (ArithmeticFunction.moebius e:ℝ) *
        ∑ a ∈ dividedAxis (tailRows n terminal k) e,
          ∑ b ∈ dividedAxis (witnessedTailCols n terminal k includeEmpty) e,
            payoff n A B s terminal C (e*a) (e*b) :=
  piece_eq_witnessed_folds_at (boundary:=OccupiedSupport.longFraction) mono large choices C read

#print axioms piece_eq_witnessed_folds_at

private theorem group_member {n e b : ℕ} {terminal : ℕ → ℤ} {k : Cell} {g : Bool×Bool}
    {includeEmpty : Bool}
    (ep : 0 < e) (hit : b ∈ dividedAxis (groupedCols n terminal k g includeEmpty) e) :
    e*b ∈ tailCols n terminal k includeEmpty ∧ label n (e*b)=g :=
  mem_filter.mp ((mem_dividedAxis ep).mp hit)

theorem grouped_divided {n e : ℕ} {terminal : ℕ → ℤ} {k : Cell}
    {includeEmpty : Bool} (ep : 0 < e) (g : Bool×Bool) :
    dividedAxis (groupedCols n terminal k g includeEmpty) e =
      (dividedAxis (tailCols n terminal k includeEmpty) e).filter fun b => label n (e*b)=g := by
  ext b
  simp only [groupedCols,mem_dividedAxis ep,mem_filter]

def foldGroup (n A B s : ℕ) (terminal : ℕ → ℤ) (k : Cell) {includeEmpty : Bool} (C : Cuts n includeEmpty) (e : ℕ) (g : Bool×Bool) : ℝ :=
  ∑ a ∈ dividedAxis (tailRows n terminal k) e,
    ∑ b ∈ dividedAxis (groupedCols n terminal k g includeEmpty) e,
      payoff n A B s terminal C (e*a) (e*b)

theorem fold_eq_groups {n A B s e : ℕ} {terminal : ℕ → ℤ} {k : Cell}
    {includeEmpty : Bool}
    (ep : 0 < e) (C : Cuts n includeEmpty) :
    (∑ a ∈ dividedAxis (tailRows n terminal k) e,
      ∑ b ∈ dividedAxis (tailCols n terminal k includeEmpty) e, payoff n A B s terminal C (e*a) (e*b)) =
      ∑ g : Bool×Bool, foldGroup n A B s terminal k C e g := by
  unfold foldGroup
  rw [sum_comm (s := (univ : Finset (Bool×Bool))) (t := dividedAxis (tailRows n terminal k) e)]
  apply sum_congr rfl
  intro a _
  simp_rw [grouped_divided ep]
  exact (sum_fiberwise_of_maps_to (fun b _ => mem_univ (label n (e*b)))
    (fun b => payoff n A B s terminal C (e*a) (e*b))).symm

/-- The same zero-shift projections are used throughout the wheel and
across the disjoint mark/parity groups. -/
theorem piece_eq_grouped_folds {n A B s : ℕ} {terminal : ℕ → ℤ} {k : Cell}
    {includeEmpty : Bool}
    (large : 3 ≤ cutoff n)
    (choices : ∀ p ∈ ordinarySet (reference n), ∃ w > 0, (terminal p,w) ∈ law p)
    (C : Cuts n includeEmpty)
    (read : ∀ m ∈ tailRows n terminal k, ∀ c ∈ tailCols n terminal k includeEmpty,
      coefficient n s terminal (m,c) =
        if m.Coprime c ∧ tests n s terminal C m c then
          HeadTailCoefficient.signedAxes n m c * (orderWeight n terminal m c).re else 0) :
    piece n A B s terminal k includeEmpty =
      ∑ e ∈ (range (2*2^k.2+1)).filter eligible, (ArithmeticFunction.moebius e:ℝ) *
        ∑ g : Bool×Bool, foldGroup n A B s terminal k C e g := by
  rw [piece_eq_folded large choices C read]
  apply sum_congr rfl
  intro e he
  have ep : 0 < e := ((mem_filter.mp he).2).elim (fun h => h ▸ Nat.one_pos)
    (fun h => (by decide : 0 < 4001).trans_le h.1)
  rw [fold_eq_groups ep C]

#print axioms piece_eq_grouped_folds

private def shortSign (m : ℕ) : ℝ := (-1:ℝ)^m.primeFactors.card

private def longSign (n c : ℕ) : ℝ :=
  markCoefficient (reference n) (mark n c) * (-1:ℝ)^(c.primeFactors ∩ ordinarySet (reference n)).card

def guardedColumnAt (n : ℕ) (boundary : ℝ) (c : ℕ) : ℂ :=
  ((if columnGuardAt n boundary c then longSign n c else 0 : ℝ) : ℂ)

abbrev guardedColumn (n c : ℕ) : ℂ := guardedColumnAt n OccupiedSupport.longFraction c

theorem guardedColumn_norm_le (n : ℕ) (boundary : ℝ) (c : ℕ) :
    ‖guardedColumnAt n boundary c‖ ≤ |markCoefficient (reference n) (mark n c)| := by
  unfold guardedColumnAt
  split_ifs
  · simp [longSign,Complex.norm_real,Real.norm_eq_abs]
  · simp

private theorem positiveWeight (mode : Bool) : 0 < modeWeight mode := by
  cases mode <;> norm_num [modeWeight]

private theorem longSign_abs {n c : ℕ} {terminal : ℕ → ℤ} {k : Cell}
    {includeEmpty : Bool}
    (height : 968 ≤ logReference n) (large : 3 ≤ cutoff n) (hc : c ∈ tailCols n terminal k includeEmpty) :
    |longSign n c| ≤ modeWeight (columnMode n c) := by
  unfold longSign
  simp only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,mul_one]
  rcases mem_insert.mp (long_read large hc).2.1 with one|marked
  · norm_num [columnMode,markChecked,modeWeight,markCoefficient,one]
  · have nonunit := (mem_markedPrimes.mp marked).1.ne_one
    obtain ⟨pos,hi⟩ := markWeight_bounds (by linarith only [height]) marked
    have mode : columnMode n c = true := by simp [columnMode,markChecked,nonunit]
    rw [mode,modeWeight,markCoefficient,ite_eq_right nonunit,abs_neg]
    change |markWeight (logReference n) (mark n c)| ≤ 0.74
    rwa [abs_of_pos pos]

private def clip (n key : ℕ) : ℕ := min (addressLimit n-2) key

private theorem clip_fit {n : ℕ} (height : 124 ≤ logReference n) (q : ℕ) :
    clip n q+1 < addressLimit n := by
  have D := addressLimit_eq (le_trans (by norm_num) height)
  have cap := min_le_left (addressLimit n-2) q
  unfold clip
  omega

private theorem clip_exact {n q : ℕ} (height : 124 ≤ logReference n) (small : q ≤ keyLimit n) :
    clip n q=q := by
  unfold clip
  have D := addressLimit_eq (le_trans (by norm_num) height)
  exact min_eq_right (by omega)

private theorem physical_row_keys {n m : ℕ} {terminal : ℕ → ℤ} {k : Cell} {boundary : ℝ}
    (theta : LegendreP2.DyadicPrimeMass.Theta4) (height : 124 ≤ logReference n) (large : 3 ≤ cutoff n)
    (choices : ∀ p ∈ ordinarySet (reference n), ∃ w > 0, (terminal p,w) ∈ law p)
    (hm : m ∈ tailRowsAt n boundary terminal k) :
    clip n (actualKey terminal (headPrime m)) = headKey terminal m ∧
      clip n (actualKey terminal (pivotPrime m)) = tailKey terminal m := by
  obtain ⟨valid,_,_,rest,word⟩ := short_read_at large hm
  have hmem : headPrime m ∈ rowWord m := by rw [word]; simp
  have pmem : pivotPrime m ∈ rowWord m := by rw [word]; simp
  have keys := ordinary_keys_of_volume (volume_lower theta height).le choices
  rw [clip_exact height (keys _ (row_word_prime valid hmem)).le,
    clip_exact height (keys _ (row_word_prime valid pmem)).le,
    headKey,tailKey,word]
  exact ⟨rfl,rfl⟩

private theorem physical_col_keys {n c : ℕ} {terminal : ℕ → ℤ}
    (theta : LegendreP2.DyadicPrimeMass.Theta4) (height : 124 ≤ logReference n)
    (choices : ∀ p ∈ ordinarySet (reference n), ∃ w > 0, (terminal p,w) ∈ law p) :
    clip n (topKey n terminal c) = topKey n terminal c ∧
      clip n (endKey n terminal c) = endKey n terminal c := by
  have keyPos : 0 < keyLimit n := Nat.ceil_pos.mpr (by linarith only [height])
  obtain ⟨topFit,botFit⟩ := HeadTailLowCuts.seam_addresses (mid:=columnWord n c) keyPos
    (fun p hp => ordinary_keys_of_volume (volume_lower theta height).le choices p (mem_col_word.mp hp).2)
  refine ⟨clip_exact height topFit.le,clip_exact height ?_⟩
  unfold endKey
  split
  · exact le_rfl
  · exact botFit.le

/-- A genuinely folded physical pair has a common ordinary prime.
A column with an empty middle contributes only at the identity divisor. -/
theorem folded_middle_nonempty {n e a b : ℕ} {terminal : ℕ → ℤ} {k : Cell}
    {includeEmpty : Bool} (large : 3 ≤ cutoff n) (fold : 1 < e)
    (ha : a ∈ dividedAxis (tailRows n terminal k) e)
    (hb : b ∈ dividedAxis (tailCols n terminal k includeEmpty) e) :
    columnWord n (e*b) ≠ [] := by
  have ep : 0 < e := Nat.zero_lt_of_lt fold
  have rv := (short_read large ((mem_dividedAxis ep).mp ha)).1
  have cp := (long_read large ((mem_dividedAxis ep).mp hb)).1.1
  obtain ⟨q,_,inCol⟩ := shared_prime fold rv cp (dvd_mul_right e a) (dvd_mul_right e b)
  exact List.ne_nil_of_mem inCol

/-- Restricting a nonidentity fold to nonempty middles leaves its actual
contribution unchanged, even if the entire short quotient is empty. -/
theorem foldGroup_strip_empty {n A B s e : ℕ} {terminal : ℕ → ℤ} {k : Cell}
    (large : 3 ≤ cutoff n) (fold : 1 < e) (C : Cuts n true) (g : Bool×Bool) :
    foldGroup n A B s terminal k C e g =
      foldGroup n A B s terminal k (⟨C.upper,C.lower,C.upperFit,C.lowerFit⟩ : Cuts n false) e g := by
  unfold foldGroup
  apply sum_congr rfl
  intro a ha
  have ep : 0 < e := Nat.zero_lt_of_lt fold
  have cols : dividedAxis (groupedCols n terminal k g true) e =
      dividedAxis (groupedCols n terminal k g false) e := by
    ext b
    rw [mem_dividedAxis ep,mem_dividedAxis ep]
    constructor
    · intro hb
      obtain ⟨inAll,same⟩ := mem_filter.mp hb
      have mid := folded_middle_nonempty large fold ha ((mem_dividedAxis ep).mpr inAll)
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp inAll).1,Or.inr mid⟩,same⟩
    · intro hb
      obtain ⟨inNonempty,same⟩ := mem_filter.mp hb
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp inNonempty).1,Or.inl rfl⟩,same⟩
  exact sum_congr cols (fun _ _ => rfl)

/-- A single folded sum on a chosen, label-homogeneous subset of the
physical column projection. -/
def foldGroupOn (n A B s : ℕ) (boundary : ℝ) (terminal : ℕ → ℤ) {includeEmpty : Bool}
    (C : Cuts n includeEmpty) (e : ℕ) (rows cols : Finset ℕ) : ℝ :=
  ∑ a ∈ dividedAxis rows e, ∑ b ∈ dividedAxis cols e,
    payoffAt n A B s boundary terminal C (e*a) (e*b)

/-- The comparison transport uses a cyclic domain containing at least a
million positions. The actual rank addresses retain their smaller bounds. -/
def comparisonAddressSize (n : ℕ) : ℝ := max (addressSize n) 1000000

theorem comparison_address_size_eq {n : ℕ} (height : 968 ≤ logReference n) :
    comparisonAddressSize n = addressSize n :=
  max_eq_left (ShiftedAddresses.padding height).large

structure ComparisonWindow where
  origin : ℕ
  span : ℕ
  period : ℕ
  fit : span+1 < period
  large : 5000 ≤ period

def ComparisonWindow.Contains (W : ComparisonWindow) (key : ℕ) : Prop :=
  W.origin ≤ key ∧ key ≤ W.origin+W.span

def ComparisonWindow.cost (W : ComparisonWindow) : ℝ := 1.018 + 0.32 * log W.period

theorem ComparisonWindow.cost_nonneg (W : ComparisonWindow) : 0 ≤ W.cost := by
  have positive : (1:ℝ) ≤ W.period := by exact_mod_cast (show 1 ≤ W.period from (by decide : 1 ≤ 5000).trans W.large)
  have := log_nonneg positive
  unfold ComparisonWindow.cost
  linarith

structure IdentityWindows where
  head : ComparisonWindow
  pivot : ComparisonWindow
  suffix : ComparisonWindow

def IdentityWindows.Covers (W : IdentityWindows) (n : ℕ) (terminal : ℕ → ℤ)
    (checked : Bool) (rows : Finset ℕ) : Prop :=
  ∀ m ∈ rows, W.head.Contains (headKey terminal m) ∧ W.pivot.Contains (tailKey terminal m) ∧
    W.suffix.Contains (residualLeft n terminal checked (headPrime m) ((rowWord m).drop 1))

def IdentityWindows.cost (W : IdentityWindows) (J : ℝ) : ℝ :=
  W.suffix.cost * (4*W.head.cost*W.pivot.cost+4*J+1)

def groupComparisonFee (n e : ℕ) (windows : Option IdentityWindows) : ℝ :=
  let J := comparisonCost (comparisonAddressSize n)
  match windows with
  | none => tailFee e J
  | some W => if e=1 then W.cost J else tailFee e J

private theorem groupComparisonFee_nonneg {n e : ℕ} (windows : Option IdentityWindows)
    (j0 : 0 ≤ comparisonCost (comparisonAddressSize n)) : 0 ≤ groupComparisonFee n e windows := by
  have old : 0 ≤ tailFee e (comparisonCost (comparisonAddressSize n)) := by
    unfold tailFee
    split <;> positivity
  cases windows with
  | none => exact old
  | some W =>
    unfold groupComparisonFee
    split_ifs
    · have := W.head.cost_nonneg
      have := W.pivot.cost_nonneg
      have := W.suffix.cost_nonneg
      unfold IdentityWindows.cost
      positivity
    · exact old

open private bit_and from OppermannP2.Analytic.HeadTail.HeadTailIntervalTransportAudit in
/-- Factor the column sign once, either into the priced tensor or into
the coefficient tested against the masked tensor. -/
private theorem group_bound_factored {n A B s e : ℕ} {terminal : ℕ → ℤ} {k : Cell} {boundary : ℝ}
    {includeEmpty : Bool}
    (theta : LegendreP2.DyadicPrimeMass.Theta4) (height : 124 ≤ logReference n)
    (large : 3 ≤ cutoff n) (ep : 0 < e)
    (choices : ∀ p ∈ ordinarySet (reference n), ∃ w > 0, (terminal p,w) ∈ law p)
    (C : Cuts n includeEmpty) (g : Bool×Bool) {rows cols : Finset ℕ}
    (rowsSub : rows ⊆ tailRowsAt n boundary terminal k)
    (colsSub : cols ⊆ tailColsAt n boundary terminal k includeEmpty)
    (labels : ∀ c ∈ cols, label n c = g) (windows : Option IdentityWindows)
    (covered : ∀ W, windows = some W → W.Covers n terminal g.2 rows)
    {S w : ℝ} (S0 : 0 ≤ S) (w0 : 0 ≤ w)
    (β v : ℕ → ℂ)
    (vnorm : ∀ b ∈ dividedAxis cols e, ‖v b‖ ≤ 1)
    (factor : ∀ b ∈ dividedAxis cols e,
      (w:ℂ)*v b*β b = guardedColumnAt n boundary (e*b))
    (raw : Bounded (dividedAxis rows e) (dividedAxis cols e)
      (fun a b => β b * (ScoreSieveOddTent.discrepancy (B-A) A ((e*a)*(e*b)):ℂ)) S) :
    |foldGroupOn n A B s boundary terminal C e rows cols| ≤
      w * (groupComparisonFee n e windows*S) := by
  let R := dividedAxis rows e
  let T := dividedAxis cols e
  let K (a b : ℕ) : ℂ := β b * (ScoreSieveOddTent.discrepancy (B-A) A ((e*a)*(e*b)):ℂ)
  let x₁ (a : ℕ) := clip n (actualKey terminal (headPrime (e*a)))
  let x₂ (a : ℕ) := clip n (actualKey terminal (pivotPrime (e*a)))
  let seam₁ (b : ℕ) := clip n (topKey n terminal (e*b))
  let seam₂ (b : ℕ) := clip n (endKey n terminal (e*b))
  let k₁ (a : ℕ) := binRank (actualKey terminal) (rowWord (e*a)) (x₁ a)
  let k₂ (a : ℕ) := binRank (actualKey terminal) (rowWord (e*a)) (x₂ a)
  let n₁ (b : ℕ) := binRank (actualKey terminal) (columnWord n (e*b)) (seam₁ b)
  let n₂ (b : ℕ) := binRank (actualKey terminal) (columnWord n (e*b)) (seam₂ b)
  let eligible₁ (a : ℕ) := CodeEligible terminal (x₁ a)
  let eligible₂ (a : ℕ) := CodeEligible terminal (x₂ a)
  let rL (a : ℕ) := residualLeft n terminal g.2 (headPrime (e*a)) ((rowWord (e*a)).drop 1)
  let rR (b : ℕ) := residualRight n (columnLevel n s (e*b)) (columnWord n (e*b))
  let weights (a b : ℕ) :=
    twoSeamWeight (seam₁ b) (x₁ a) (x₂ a) (seam₂ b)
      (bit (eligible₁ a) * tieWeight (k₁ a) (n₁ b))
      (bit (eligible₂ a) * tieWeight (k₂ a) (n₂ b))
      (bit (eligible₁ a) * bit (eligible₂ a) *
        jointTie (x₁ a) (x₂ a) (k₁ a) (k₂ a) (k₁ a) (n₁ b) (n₂ b) (n₁ b))
  let G (a b : ℕ) := bit (rL a < rR b) *
    (bit (seam₁ b ≤ x₁ a ∧ x₁ a < C.upper (e*b)) *
     bit (C.lower (e*b) ≤ x₂ a ∧ x₂ a < seam₂ b+1) * weights a b * K a b)
  let u (a : ℕ) : ℂ := (shortSign (e*a):ℂ)
  let D := ⌈comparisonAddressSize n⌉₊
  have liftD : addressLimit n ≤ D := Nat.ceil_le_ceil (le_max_left _ _)
  have lift (q : ℕ) (bound : q < addressLimit n) : q < D := bound.trans_le liftD
  have pad : Padding D (comparisonAddressSize n) := ⟨le_max_right _ _,rfl⟩
  have rh (a : ℕ) (ha : a ∈ R) : e*a ∈ tailRowsAt n boundary terminal k :=
    rowsSub ((mem_dividedAxis ep).mp ha)
  have ch (b : ℕ) (hb : b ∈ T) : e*b ∈ tailColsAt n boundary terminal k includeEmpty :=
    colsSub ((mem_dividedAxis ep).mp hb)
  by_cases hR : R.Nonempty
  swap
  · have empty := Finset.not_nonempty_iff_eq_empty.mp hR
    change |∑ a ∈ R, ∑ b ∈ T, payoffAt n A B s boundary terminal C (e*a) (e*b)| ≤ _
    rw [empty,sum_empty,abs_zero]
    exact mul_nonneg w0 (mul_nonneg (groupComparisonFee_nonneg windows pad.nonneg) S0)
  have Dpos : 0 < D := Nat.ceil_pos.mpr ((by norm_num : (0:ℝ)<1000000).trans_le pad.large)
  let _ : NeZero D := ⟨Dpos.ne'⟩
  have geomR (a : ℕ) (ha : a∈R) := short_read_at large (rh a ha)
  have keysR (a : ℕ) (ha : a∈R) := physical_row_keys theta height large choices (rh a ha)
  have keysC (b : ℕ) (_ : b∈T) := physical_col_keys (c:=e*b) theta height choices
  have foldedKeysC (he : 1 < e) (b : ℕ) (hb : b∈T) :
      seam₁ b = topKey n terminal (e*b) ∧ seam₂ b = botKey n terminal (e*b) := by
    obtain ⟨a,ha⟩ := hR
    have rv := (geomR a ha).1
    have cp := (long_read_at large (ch b hb)).1.1
    obtain ⟨q,_,inCol⟩ := shared_prime he rv cp (dvd_mul_right e a) (dvd_mul_right e b)
    have mid := List.ne_nil_of_mem inCol
    exact ⟨(keysC b hb).1,(keysC b hb).2.trans (ite_eq_right mid)⟩
  have oldMask : Bounded R T G (tailFee e (comparisonCost (comparisonAddressSize n))*S) :=
    tail_intervals_when_folded ep choices (fun m hm => (short_read_at large (rowsSub hm)).1)
      (fun c hc => (long_read_at large (colsSub hc)).1.1) raw S0 pad
      x₁ x₂ seam₁ seam₂ seam₁ (fun b => C.upper (e*b)) (fun b => C.lower (e*b)) (fun b => seam₂ b+1)
      (fun _ => lift _ ((Nat.lt_succ_self _).trans (clip_fit height _)))
      (fun _ => lift _ ((Nat.lt_succ_self _).trans (clip_fit height _)))
      (fun _ => lift _ (clip_fit height _)) (fun _ => lift _ ((Nat.lt_succ_self _).trans (clip_fit height _)))
      (fun _ => lift _ ((Nat.lt_succ_self _).trans (clip_fit height _)))
      (fun _ => lift _ (C.upperFit _)) (fun _ => lift _ (C.lowerFit _)) (fun _ => keysR) foldedKeysC
      k₁ k₂ k₁ n₁ n₂ n₁ eligible₁ eligible₂ rL rR
      (fun a => lift _ (residual_addresses (le_trans (by norm_num) height) terminal g.2 0 (headPrime (e*a)) [] ((rowWord (e*a)).drop 1)).1)
      (fun b => lift _ (residual_addresses (le_trans (by norm_num) height) terminal g.2 (columnLevel n s (e*b)) 1 (columnWord n (e*b)) []).2)
  have masked : Bounded R T G (groupComparisonFee n e windows*S) := by
    cases windows with
    | none => exact oldMask
    | some W =>
      by_cases he : e=1
      swap
      · simpa only [groupComparisonFee,he,ite_false] using oldMask
      have occ (a : ℕ) (ha : a ∈ R) :
          W.head.Contains (x₁ a) ∧ W.pivot.Contains (x₂ a) ∧ W.suffix.Contains (rL a) := by
        have h := covered W rfl (e*a) ((mem_dividedAxis ep).mp ha)
        exact ⟨by simpa only [x₁,(keysR a ha).1] using h.1,
          by simpa only [x₂,(keysR a ha).2] using h.2.1, h.2.2⟩
      let _ : NeZero W.head.period := ⟨((by decide : 0 < 5000).trans_le W.head.large).ne'⟩
      let _ : NeZero W.pivot.period := ⟨((by decide : 0 < 5000).trans_le W.pivot.large).ne'⟩
      let _ : NeZero W.suffix.period := ⟨((by decide : 0 < 5000).trans_le W.suffix.large).ne'⟩
      rw [groupComparisonFee, ite_eq_left he]
      simpa only [IdentityWindows.cost,ComparisonWindow.cost] using
        LocalComparisonWindows.transport_tail raw S0 pad W.head.large W.pivot.large W.suffix.large
          x₁ x₂ rL seam₁ seam₂ seam₁ (fun b => C.upper (e*b)) (fun b => C.lower (e*b)) (fun b => seam₂ b+1) rR
          (fun _ => lift _ ((Nat.lt_succ_self _).trans (clip_fit height _)))
          (fun _ => lift _ ((Nat.lt_succ_self _).trans (clip_fit height _)))
          (fun _ => lift _ (clip_fit height _)) (fun _ => lift _ ((Nat.lt_succ_self _).trans (clip_fit height _)))
          (fun _ => lift _ ((Nat.lt_succ_self _).trans (clip_fit height _)))
          (fun _ => lift _ (C.upperFit _)) (fun _ => lift _ (C.lowerFit _))
          k₁ k₂ k₁ n₁ n₂ n₁ eligible₁ eligible₂
          W.head.origin W.head.span W.pivot.origin W.pivot.span W.suffix.origin W.suffix.span
          W.head.fit W.pivot.fit W.suffix.fit (fun a ha => (occ a ha).1)
          (fun a ha => (occ a ha).2.1) (fun a ha => (occ a ha).2.2)
  have unorm (a : ℕ) (_ : a∈R) : ‖u a‖ ≤ 1 := by
    simp [u,shortSign]
  have bound := masked u v unorm vnorm
  have exactPair (a : ℕ) (ha : a∈R) (b : ℕ) (hb : b∈T) :
      payoffAt n A B s boundary terminal C (e*a) (e*b) = w * (u a * v b * G a b).re := by
    have word := (geomR a ha).2.2.2
    obtain ⟨rest,word⟩ := word
    have headVal : headKey terminal (e*a) = actualKey terminal (headPrime (e*a)) := by
      rw [headKey,word]
      rfl
    have tailVal : tailKey terminal (e*a) = actualKey terminal (pivotPrime (e*a)) := by
      rw [tailKey,word]
      rfl
    have read₁ := (keysR a ha).1.trans headVal
    have read₂ := (keysR a ha).2.trans tailVal
    have readTop := (keysC b hb).1
    have readBot := (keysC b hb).2
    have parity : suffixMode n (e*b) = g.2 := congrArg Prod.snd (labels _ ((mem_dividedAxis ep).mp hb))
    have rEq : rL a = residualLeft n terminal (suffixMode n (e*b)) (headPrime (e*a)) ((rowWord (e*a)).drop 1) := by
      unfold rL
      rw [parity]
    have seamEq : weights a b = orderWeight n terminal (e*a) (e*b) := by
      by_cases empty : columnWord n (e*b) = []
      · have headMem : headPrime (e*a) ∈ rowWord (e*a) := by rw [word]; simp
        have pivotMem : pivotPrime (e*a) ∈ rowWord (e*a) := by rw [word]; simp
        have headOrd := row_word_prime (geomR a ha).1 headMem
        have pivotOrd := row_word_prime (geomR a ha).1 pivotMem
        have first : seam₁ b < x₁ a := by
          dsimp only [seam₁,x₁]
          rw [readTop,read₁,topKey,empty]
          exact key_pos (mem_ordinarySet.mp headOrd).2.1 (choices _ headOrd)
        have last : x₂ a < seam₂ b := by
          dsimp only [x₂,seam₂]
          rw [read₂,readBot,endKey,ite_eq_left empty]
          exact ordinary_keys_of_volume (volume_lower theta height).le choices _ pivotOrd
        rw [orderWeight,ite_eq_left empty]
        simp only [weights,twoSeamWeight_eq,first.le,last.le,true_and,ite_true,
          Nat.ne_of_lt first,Nat.ne_of_lt last,ite_false]
      · rw [orderWeight,ite_eq_right empty]
        dsimp only [weights,k₁,k₂,n₁,n₂,eligible₁,eligible₂,tailOrderWeight,guardedTie,guardedJoint,
          x₁,x₂,seam₁,seam₂]
        rw [(keysR a ha).1,(keysR a ha).2,readTop,readBot,endKey,ite_eq_right empty]
    have maskEq : G a b =
        bit (pairTest n s terminal (C.upper (e*b)) (C.lower (e*b)) (e*a) (e*b)) *
          (orderWeight n terminal (e*a) (e*b) * K a b) := by
      dsimp only [G,rR,pairTest,x₁,x₂,seam₁,seam₂]
      rw [readTop,readBot,read₁,read₂,rEq,seamEq]
      simp only [bit_and]
      ring
    rw [maskEq,←Complex.re_ofReal_mul]
    unfold K
    have arranged :
        (w:ℂ)*(u a*v b*(bit (pairTest n s terminal (C.upper (e*b)) (C.lower (e*b)) (e*a) (e*b)) *
          (orderWeight n terminal (e*a) (e*b) *
            (β b*(ScoreSieveOddTent.discrepancy (B-A) A ((e*a)*(e*b)):ℂ))))) =
        (w*v b*β b)*u a*bit (pairTest n s terminal (C.upper (e*b)) (C.lower (e*b)) (e*a) (e*b)) *
          orderWeight n terminal (e*a) (e*b) *
          (ScoreSieveOddTent.discrepancy (B-A) A ((e*a)*(e*b)):ℂ) := by ring
    rw [arranged,factor b hb]
    by_cases col : columnGuardAt n boundary (e*b)
    · by_cases gate : pairTest n s terminal (C.upper (e*b)) (C.lower (e*b)) (e*a) (e*b)
      · simp only [payoffAt,testsAt,columnTestAt,col,gate,true_and,ite_true,guardedColumnAt,u,bit,mul_one,
          ←Complex.ofReal_mul,Complex.re_ofReal_mul,Complex.re_mul_ofReal,
          HeadTailCoefficient.signedAxes,shortSign,longSign]
        ring
      · simp [payoffAt,testsAt,columnTestAt,col,gate,bit]
    · simp [payoffAt,testsAt,columnTestAt,col,guardedColumnAt]
  have exactSum :
      foldGroupOn n A B s boundary terminal C e rows cols = w * (∑ a∈R,∑ b∈T,u a*v b*G a b).re := by
    unfold foldGroupOn
    simp only [Complex.re_sum,mul_sum]
    apply sum_congr rfl
    intro a ha
    apply sum_congr rfl
    intro b hb
    exact exactPair a ha b hb
  rw [exactSum,abs_mul,abs_of_nonneg w0]
  exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans bound) w0

/-- Apply the actual tail packet on a single quotient and its mark/parity
group. The mode weight is paid outside the unweighted input tensor. -/
theorem group_bound {n A B s e : ℕ} {terminal : ℕ → ℤ} {k : Cell}
    {includeEmpty : Bool}
    (theta : LegendreP2.DyadicPrimeMass.Theta4) (height : 968 ≤ logReference n)
    (large : 3 ≤ cutoff n) (ep : 0 < e)
    (choices : ∀ p ∈ ordinarySet (reference n), ∃ w > 0, (terminal p,w) ∈ law p)
    (C : Cuts n includeEmpty) (g : Bool×Bool) {S : ℝ} (S0 : 0 ≤ S)
    (raw : Bounded (dividedAxis (tailRows n terminal k) e) (dividedAxis (groupedCols n terminal k g includeEmpty) e)
      (fun a b => (ScoreSieveOddTent.discrepancy (B-A) A ((e*a)*(e*b)):ℂ)) S) :
    |foldGroup n A B s terminal k C e g| ≤
      modeWeight g.1 * (tailFee e (comparisonCost (addressSize n))*S) := by
  let w := modeWeight g.1
  let v (b : ℕ) : ℂ := ((if columnGuard n (e*b) then longSign n (e*b)/w else 0 :ℝ):ℂ)
  have wp : 0 < w := positiveWeight g.1
  rw [←comparison_address_size_eq height]
  refine group_bound_factored (boundary:=OccupiedSupport.longFraction) theta (by linarith only [height])
    large ep choices C g (rows:=tailRows n terminal k) (cols:=groupedCols n terminal k g includeEmpty)
    (fun _ h => h) (fun _ h => (mem_filter.mp h).1) (fun _ h => (mem_filter.mp h).2)
    none (by simp) S0 wp.le (fun _ => 1) v ?_ ?_ (by simpa only [one_mul] using raw)
  · intro b hb
    unfold v
    by_cases ok : columnGuard n (e*b)
    · rw [ite_eq_left ok,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos wp]
      have group := group_member ep hb
      have sign := longSign_abs height large group.1
      have mode : columnMode n (e*b) = g.1 := congrArg Prod.fst group.2
      rw [mode] at sign
      exact (div_le_one wp).mpr sign
    · simp [ok]
  · intro b _
    change (w:ℂ) * v b * 1 = guardedColumn n (e*b)
    unfold v guardedColumn guardedColumnAt
    change (w:ℂ) * ((if columnGuard n (e*b) then longSign n (e*b)/w else 0 : ℝ):ℂ)*1 =
      ((if columnGuard n (e*b) then longSign n (e*b) else 0 : ℝ):ℂ)
    by_cases ok : columnGuard n (e*b)
    · rw [ite_eq_left ok,ite_eq_left ok,mul_one,←Complex.ofReal_mul]
      congr 1
      field_simp [wp.ne']
    · simp [ok]

/-- Preserve the actual guarded column weight, including the mark
coefficient, inside the priced tensor on any chosen support. -/
theorem group_bound_guarded_on {n A B s e : ℕ} {terminal : ℕ → ℤ} {k : Cell}
    {includeEmpty : Bool} {boundary : ℝ} {rows cols : Finset ℕ}
    (theta : LegendreP2.DyadicPrimeMass.Theta4) (height : 846 ≤ logReference n)
    (large : 3 ≤ cutoff n) (ep : 0 < e)
    (choices : ∀ p ∈ ordinarySet (reference n), ∃ w > 0, (terminal p,w) ∈ law p)
    (C : Cuts n includeEmpty) (g : Bool×Bool)
    (rowsSub : rows ⊆ tailRowsAt n boundary terminal k)
    (colsSub : cols ⊆ tailColsAt n boundary terminal k includeEmpty)
    (labels : ∀ c ∈ cols, label n c = g) {S : ℝ} (S0 : 0 ≤ S)
    (raw : Bounded (dividedAxis rows e) (dividedAxis cols e)
      (fun a b => guardedColumnAt n boundary (e*b) *
        (ScoreSieveOddTent.discrepancy (B-A) A ((e*a)*(e*b)):ℂ)) S) :
    |foldGroupOn n A B s boundary terminal C e rows cols| ≤ tailFee e (comparisonCost (comparisonAddressSize n))*S := by
  simpa only [one_mul,groupComparisonFee] using group_bound_factored theta (le_trans (by norm_num) height) large ep choices C g
    rowsSub colsSub labels none (by simp) S0 (w:=1) zero_le_one (fun b => guardedColumnAt n boundary (e*b)) (fun _ => 1)
    (fun _ _ => by simp) (fun _ _ => by simp) raw

/-- Keep the same exact guarded fold, with the three strict comparisons
priced on their occupied row intervals in the identity term. -/
theorem group_bound_guarded_local {n A B s e : ℕ} {terminal : ℕ → ℤ} {k : Cell}
    {includeEmpty : Bool} {boundary : ℝ} {rows cols : Finset ℕ}
    (theta : LegendreP2.DyadicPrimeMass.Theta4) (height : 846 ≤ logReference n)
    (large : 3 ≤ cutoff n) (ep : 0 < e)
    (choices : ∀ p ∈ ordinarySet (reference n), ∃ w > 0, (terminal p,w) ∈ law p)
    (C : Cuts n includeEmpty) (g : Bool×Bool)
    (rowsSub : rows ⊆ tailRowsAt n boundary terminal k)
    (colsSub : cols ⊆ tailColsAt n boundary terminal k includeEmpty)
    (labels : ∀ c ∈ cols, label n c = g) {S : ℝ} (S0 : 0 ≤ S)
    (W : IdentityWindows) (cover : W.Covers n terminal g.2 rows)
    (raw : Bounded (dividedAxis rows e) (dividedAxis cols e)
      (fun a b => guardedColumnAt n boundary (e*b) *
        (ScoreSieveOddTent.discrepancy (B-A) A ((e*a)*(e*b)):ℂ)) S) :
    |foldGroupOn n A B s boundary terminal C e rows cols| ≤ groupComparisonFee n e (some W)*S := by
  have covered : ∀ V, some W = some V → V.Covers n terminal g.2 rows := by
    intro V eq
    cases eq
    exact cover
  simpa only [one_mul] using group_bound_factored theta (le_trans (by norm_num) height) large ep choices C g
    rowsSub colsSub labels (some W) covered S0 (w:=1) zero_le_one
    (fun b => guardedColumnAt n boundary (e*b)) (fun _ => 1)
    (fun _ _ => by simp) (fun _ _ => by simp) raw

/-- Preserve the actual guarded mark coefficient inside the input
tensor. The comparison masks then charge no additional mode weight. -/
theorem group_bound_guarded {n A B s e : ℕ} {terminal : ℕ → ℤ} {k : Cell}
    {includeEmpty : Bool}
    (theta : LegendreP2.DyadicPrimeMass.Theta4) (height : 968 ≤ logReference n)
    (large : 3 ≤ cutoff n) (ep : 0 < e)
    (choices : ∀ p ∈ ordinarySet (reference n), ∃ w > 0, (terminal p,w) ∈ law p)
    (C : Cuts n includeEmpty) (g : Bool×Bool) {S : ℝ} (S0 : 0 ≤ S)
    (raw : Bounded (dividedAxis (tailRows n terminal k) e) (dividedAxis (groupedCols n terminal k g includeEmpty) e)
      (fun a b => guardedColumn n (e*b) * (ScoreSieveOddTent.discrepancy (B-A) A ((e*a)*(e*b)):ℂ)) S) :
    |foldGroup n A B s terminal k C e g| ≤ tailFee e (comparisonCost (addressSize n))*S := by
  rw [←comparison_address_size_eq height]
  exact group_bound_guarded_on theta (by linarith only [height]) large ep choices C g
    (rows:=tailRows n terminal k) (cols:=groupedCols n terminal k g includeEmpty)
    (boundary:=OccupiedSupport.longFraction) (fun _ h => h) (fun _ h => (mem_filter.mp h).1)
    (fun _ h => (mem_filter.mp h).2) S0 raw

#print axioms uniform_cuts_at
#print axioms piece_eq_grouped_folds
#print axioms group_bound
#print axioms group_bound_guarded_local
#print axioms group_bound_guarded
#print axioms group_bound_guarded_on

end
end OppermannP2.ShiftedTailTransport
