import OppermannP2.Analytic.HeadTail.HeadTailActualBoxAudit
import OppermannP2.Analytic.HeadTail.HeadTailBoxKernelAudit
import OppermannP2.Analytic.HeadTail.HeadTailDisjointAudit
import OppermannP2.Analytic.HeadTail.HeadTailKernelEnergyAudit
import OppermannP2.Analytic.HeadTail.HeadTailEmptyMiddleCutsAudit

/-! Exact tail lane on the zero-shift projections, with one chart per
physical column and disjoint mark/parity groups on the long axis. -/

namespace OppermannP2.HeadTailTailBox

open Finset Real
open TentTailCount (reference logReference cutoff)
open LegendreP2.FullScore (Cell)
open LegendreP2.Comparison
open EulerScoreLaw (law)
open ScoreSievePhysicalAxes ScoreSievePhysicalPackets ScoreSievePhysical
open ScoreSieveShiftedAssembly ScoreSieveCoprime ScoreSieveWordMasks
open ScoreSievePhysicalFootprint (log2_box)
open HeadTailAddresses HeadTailPhysicalCuts HeadTailFoldWheel HeadTailFoldTransport
open HeadTailActualBox HeadTailBoxKernel
open HeadTailDisjointAudit (modeWeight)
open scoped Classical

noncomputable section

def tailRows (n : ℕ) (terminal : ℕ → ℤ) (k : Cell) : Finset ℕ :=
  (shortCoordinates n terminal k).filter fun m =>
    ∃ p q rest, rowWord m = p :: q :: rest

def tailCols (n : ℕ) (terminal : ℕ → ℤ) (k : Cell) (includeEmpty : Bool := false) : Finset ℕ :=
  (longCoordinates n terminal k).filter fun c => includeEmpty = true ∨ columnWord n c ≠ []

@[simp] theorem tailCols_all (n : ℕ) (terminal : ℕ → ℤ) (k : Cell) :
    tailCols n terminal k true = longCoordinates n terminal k := by
  simp [tailCols]

def label (n c : ℕ) : Bool × Bool := (columnMode n c, suffixMode n c)

def groupedCols (n : ℕ) (terminal : ℕ → ℤ) (k : Cell) (g : Bool × Bool)
    (includeEmpty : Bool := false) : Finset ℕ :=
  (tailCols n terminal k includeEmpty).filter fun c => label n c = g

def headPrime (m : ℕ) : ℕ := (rowWord m).headD 1
def pivotPrime (m : ℕ) : ℕ := ((rowWord m).drop 1).headD 1

private theorem point_read {n : ℕ} {terminal : ℕ → ℤ} {k x : Cell}
    (large : 3 ≤ cutoff n) (hx : x ∈ points n 0 terminal k) :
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

private theorem short_read {n m : ℕ} {terminal : ℕ → ℤ} {k : Cell}
    (large : 3 ≤ cutoff n) (hm : m ∈ tailRows n terminal k) :
    rowOK n m ∧ m ∈ Ico (2^k.2) (2*(2^k.2)) ∧ Odd m ∧
      ∃ rest, rowWord m = headPrime m :: pivotPrime m :: rest := by
  obtain ⟨short,p,q,rest,word⟩ := mem_filter.mp hm
  obtain ⟨x,hx,rfl⟩ := mem_image.mp short
  obtain ⟨rv,_,_,odd,_⟩ := point_read large hx
  have dyad := congrArg Prod.snd (mem_filter.mp hx).2
  have win := (Nat.log2_eq_iff rv.1.ne').mp dyad
  refine ⟨rv,mem_Ico.mpr ⟨win.1,by simpa only [pow_succ,Nat.mul_comm] using win.2⟩,odd,rest,?_⟩
  simp [headPrime,pivotPrime,word]

private theorem long_read {n c : ℕ} {terminal : ℕ → ℤ} {k : Cell}
    {includeEmpty : Bool}
    (large : 3 ≤ cutoff n) (hc : c ∈ tailCols n terminal k includeEmpty) :
    columnOK c ∧ mark n c ∈ allMarks (reference n) ∧
      c ∈ Ico (2^k.1) (2*(2^k.1)) ∧ Odd c ∧ (includeEmpty = true ∨ columnWord n c ≠ []) := by
  obtain ⟨long,middle⟩ := mem_filter.mp hc
  obtain ⟨x,hx,rfl⟩ := mem_image.mp long
  obtain ⟨_,cv,legal,_,odd⟩ := point_read large hx
  have dyad := congrArg Prod.fst (mem_filter.mp hx).2
  have win := (Nat.log2_eq_iff cv.1.ne').mp dyad
  exact ⟨cv,legal,mem_Ico.mpr ⟨win.1,by simpa only [pow_succ,Nat.mul_comm] using win.2⟩,odd,middle⟩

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

abbrev testAt (n s : ℕ) (terminal : ℕ → ℤ) (U L m c : ℕ) : Prop :=
  columnGuard n c ∧ pairTest n s terminal U L m c

abbrev tests (n s : ℕ) (terminal : ℕ → ℤ) {includeEmpty : Bool} (C : Cuts n includeEmpty) (m c : ℕ) : Prop :=
  testAt n s terminal (C.upper c) (C.lower c) m c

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
theorem uniform_cuts {n s : ℕ} {terminal : ℕ → ℤ} {k : Cell}
    {includeEmpty : Bool}
    (theta : LegendreP2.DyadicPrimeMass.Theta4) (xp : 0 < reference n)
    (height : 1000 ≤ logReference n) (large : 3 ≤ cutoff n)
    (choices : ∀ p ∈ ordinarySet (reference n), ∃ w > 0, (terminal p,w) ∈ law p) :
    ∃ C : Cuts n includeEmpty, ∀ m ∈ tailRows n terminal k, ∀ c ∈ tailCols n terminal k includeEmpty,
      coefficient n s terminal (m,c) =
        if m.Coprime c ∧ tests n s terminal C m c then
          HeadTailCoefficient.signedAxes n m c * (orderWeight n terminal m c).re else 0 := by
  have positive : 0 < addressLimit n := Nat.ceil_pos.mpr (by unfold addressSize; linarith only [height])
  have pick (c : ℕ) : ∃ U < addressLimit n, ∃ L < addressLimit n,
      ∀ m ∈ tailRows n terminal k, c ∈ tailCols n terminal k includeEmpty →
        coefficient n s terminal (m,c) =
        if m.Coprime c ∧ testAt n s terminal U L m c then
          HeadTailCoefficient.signedAxes n m c * (orderWeight n terminal m c).re else 0 := by
    by_cases hc : c ∈ tailCols n terminal k includeEmpty
    · obtain ⟨cv,legal,_,_,middle⟩ := long_read large hc
      have pos : 1 ≤ mark n c := by
        rcases mem_insert.mp legal with unit|marked
        · simp [unit]
        · exact (mem_markedPrimes.mp marked).1.one_lt.le
      have low := long_is_low large (mem_filter.mp hc).1
      by_cases empty : columnWord n c = []
      · obtain ⟨U,UF,L,LF,read⟩ := HeadTailEmptyMiddleCuts.empty_column (s:=s) (b:=0.4459)
          theta xp height large choices cv pos low empty
        refine ⟨U,UF,L,LF,fun m hm _ => ?_⟩
        obtain ⟨rv,_,_,rest,word⟩ := short_read large hm
        have cop : m.Coprime c := by
          by_contra hc
          have hg : 1 < m.gcd c := by
            have gp := Nat.gcd_pos_of_pos_left c rv.1
            change m.gcd c ≠ 1 at hc
            omega
          obtain ⟨p,_,hp⟩ := shared_prime hg rv cv.1 (Nat.gcd_dvd_left m c) (Nat.gcd_dvd_right m c)
          simp [empty] at hp
        rw [coefficient_of_low_column large low]
        trans (if testAt n s terminal U L m c then
          HeadTailCoefficient.signedAxes n m c * (orderWeight n terminal m c).re else 0)
        · simpa [testAt,pairTest,columnGuard,topKey,top,word,orderWeight,endKey,empty,and_assoc] using
            read m (headPrime m) (pivotPrime m) rest rv word
        · exact if_congr (and_iff_right cop).symm rfl rfl
      · obtain ⟨U,UF,L,LF,read⟩ := tail_column (s:=s) (b:=0.4459) theta xp height large choices cv pos low empty
        refine ⟨U,UF,L,LF,fun m hm _ => ?_⟩
        obtain ⟨rv,_,_,rest,word⟩ := short_read large hm
        rw [coefficient_of_low_column large low]
        simpa only [testAt,pairTest,columnGuard,endKey,orderWeight,ite_eq_right empty,topKey,botKey,
          word,List.drop_succ_cons,List.drop_zero,and_assoc] using read m (headPrime m) (pivotPrime m) rest rv word
    · exact ⟨0,positive,0,positive,fun _ _ h => (hc h).elim⟩
  choose U UF L LF facts using pick
  refine ⟨⟨U,L,UF,LF⟩,fun m hm c hc => ?_⟩
  exact facts c m hm hc

/-- Coprimality is the only remaining nonseparated arithmetic condition
on the actual tail lane. It expands over the eligible wheel. -/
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
          ∑ b ∈ dividedAxis (tailCols n terminal k includeEmpty) e, payoff n A B s terminal C (e*a) (e*b) := by
  unfold piece
  have exactPair (m : ℕ) (hm : m ∈ tailRows n terminal k) (c : ℕ) (hc : c ∈ tailCols n terminal k includeEmpty) :
      coefficient n s terminal (m,c)*ScoreSieveOddTent.discrepancy (B-A) A (m*c) =
        if m.Coprime c then payoff n A B s terminal C m c else 0 := by
    rw [read m hm c hc]
    unfold payoff
    by_cases cop : m.Coprime c
    · rw [ite_eq_left cop]
      by_cases gate : tests n s terminal C m c
      · rw [ite_eq_left (And.intro cop gate),ite_eq_left gate]
      · rw [ite_eq_right (fun h => gate h.2),ite_eq_right gate,zero_mul]
    · rw [ite_eq_right (fun h => cop h.1),ite_eq_right cop,zero_mul]
  have part := sum_congr (s₁:=tailRows n terminal k) rfl (fun m hm =>
    sum_congr (s₁:=tailCols n terminal k includeEmpty) rfl (exactPair m hm))
  refine part.trans (sum_folded (terminal:=terminal) _ _ _ (fun m hm =>
    ⟨(short_read large hm).1.1, (mem_Ico.mp (short_box large hm)).2.le⟩) (payoff n A B s terminal C) ?_)
  intro m hm c hc nz
  have rv := (short_read large hm).1
  have cp := (long_read large hc).1.1
  by_cases empty : columnWord n c = []
  · exact empty_column_common_keys rv cp empty
  · exact tail_common_keys rv cp choices (fun zero => nz (by simp [payoff,orderWeight,empty,zero]))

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

private theorem positiveWeight (mode : Bool) : 0 < modeWeight mode := by
  cases mode <;> norm_num [modeWeight]

private theorem longSign_abs {n c : ℕ} {terminal : ℕ → ℤ} {k : Cell}
    {includeEmpty : Bool}
    (height : 1000 ≤ logReference n) (large : 3 ≤ cutoff n) (hc : c ∈ tailCols n terminal k includeEmpty) :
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

private theorem clip_fit {n : ℕ} (height : 1000 ≤ logReference n) (q : ℕ) :
    clip n q+1 < addressLimit n := by
  have D := addressLimit_eq height
  have cap := min_le_left (addressLimit n-2) q
  unfold clip
  omega

private theorem clip_exact {n q : ℕ} (height : 1000 ≤ logReference n) (small : q ≤ keyLimit n) :
    clip n q=q := by
  unfold clip
  have D := addressLimit_eq height
  exact min_eq_right (by omega)

private theorem physical_row_keys {n m : ℕ} {terminal : ℕ → ℤ} {k : Cell}
    (theta : LegendreP2.DyadicPrimeMass.Theta4) (height : 1000 ≤ logReference n) (large : 3 ≤ cutoff n)
    (choices : ∀ p ∈ ordinarySet (reference n), ∃ w > 0, (terminal p,w) ∈ law p)
    (hm : m ∈ tailRows n terminal k) :
    clip n (actualKey terminal (headPrime m)) = headKey terminal m ∧
      clip n (actualKey terminal (pivotPrime m)) = tailKey terminal m := by
  obtain ⟨valid,_,_,rest,word⟩ := short_read large hm
  have hmem : headPrime m ∈ rowWord m := by rw [word]; simp
  have pmem : pivotPrime m ∈ rowWord m := by rw [word]; simp
  rw [clip_exact height (ordinary_keys theta height choices _ (row_word_prime valid hmem)).le,
    clip_exact height (ordinary_keys theta height choices _ (row_word_prime valid pmem)).le,
    headKey,tailKey,word]
  exact ⟨rfl,rfl⟩

private theorem physical_col_keys {n c : ℕ} {terminal : ℕ → ℤ}
    (theta : LegendreP2.DyadicPrimeMass.Theta4) (height : 1000 ≤ logReference n)
    (choices : ∀ p ∈ ordinarySet (reference n), ∃ w > 0, (terminal p,w) ∈ law p) :
    clip n (topKey n terminal c) = topKey n terminal c ∧
      clip n (endKey n terminal c) = endKey n terminal c := by
  have keyPos : 0 < keyLimit n := Nat.ceil_pos.mpr (by linarith only [height])
  obtain ⟨topFit,botFit⟩ := HeadTailLowCuts.seam_addresses (mid:=columnWord n c) keyPos
    (fun p hp => ordinary_keys theta height choices p (mem_col_word.mp hp).2)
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

open private bit_and from OppermannP2.Analytic.HeadTail.HeadTailIntervalTransportAudit in
/-- Apply the actual tail packet on a single quotient and its mark/parity
group. The input tensor can use the actual reciprocal and density prices. -/
theorem group_bound {n A B s e : ℕ} {terminal : ℕ → ℤ} {k : Cell}
    {includeEmpty : Bool}
    (theta : LegendreP2.DyadicPrimeMass.Theta4) (height : 1000 ≤ logReference n)
    (large : 3 ≤ cutoff n) (ep : 0 < e)
    (choices : ∀ p ∈ ordinarySet (reference n), ∃ w > 0, (terminal p,w) ∈ law p)
    (C : Cuts n includeEmpty) (g : Bool×Bool) {S : ℝ} (S0 : 0 ≤ S)
    (raw : Bounded (dividedAxis (tailRows n terminal k) e) (dividedAxis (groupedCols n terminal k g includeEmpty) e)
      (fun a b => (ScoreSieveOddTent.discrepancy (B-A) A ((e*a)*(e*b)):ℂ)) S) :
    |foldGroup n A B s terminal k C e g| ≤
      modeWeight g.1 * (tailFee e (comparisonCost (addressSize n))*S) := by
  let R := dividedAxis (tailRows n terminal k) e
  let T := dividedAxis (groupedCols n terminal k g includeEmpty) e
  let w := modeWeight g.1
  let K (a b : ℕ) : ℂ := (ScoreSieveOddTent.discrepancy (B-A) A ((e*a)*(e*b)):ℂ)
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
  let v (b : ℕ) : ℂ := ((if columnGuard n (e*b) then longSign n (e*b)/w else 0 :ℝ):ℂ)
  have wp : 0 < w := positiveWeight g.1
  by_cases hR : R.Nonempty
  swap
  · have empty := Finset.not_nonempty_iff_eq_empty.mp hR
    change |∑ a ∈ R, ∑ b ∈ T, payoff n A B s terminal C (e*a) (e*b)| ≤ _
    rw [empty,sum_empty,abs_zero]
    have J0 := (HeadTailAddresses.padding height).nonneg
    unfold tailFee
    split <;> positivity
  have Dpos : 0 < addressLimit n := Nat.ceil_pos.mpr (by unfold addressSize; linarith only [height])
  let _ : NeZero (addressLimit n) := ⟨Dpos.ne'⟩
  have geomR (a : ℕ) (ha : a∈R) := short_read large ((mem_dividedAxis ep).mp ha)
  have groupC (b : ℕ) (hb : b∈T) := group_member ep hb
  have keysR (a : ℕ) (ha : a∈R) := physical_row_keys theta height large choices ((mem_dividedAxis ep).mp ha)
  have keysC (b : ℕ) (_ : b∈T) := physical_col_keys (c:=e*b) theta height choices
  have foldedKeysC (he : 1 < e) (b : ℕ) (hb : b∈T) :
      seam₁ b = topKey n terminal (e*b) ∧ seam₂ b = botKey n terminal (e*b) := by
    obtain ⟨a,ha⟩ := hR
    have mid := folded_middle_nonempty large he ha ((mem_dividedAxis ep).mpr (groupC b hb).1)
    exact ⟨(keysC b hb).1,(keysC b hb).2.trans (ite_eq_right mid)⟩
  have masked : Bounded R T G (tailFee e (comparisonCost (addressSize n))*S) :=
    tail_intervals_when_folded ep choices (fun m hm => (short_read large hm).1)
      (fun c hc => (long_read large (mem_filter.mp hc).1).1.1) raw S0 (HeadTailAddresses.padding height)
      x₁ x₂ seam₁ seam₂ seam₁ (fun b => C.upper (e*b)) (fun b => C.lower (e*b)) (fun b => seam₂ b+1)
      (fun _ => (Nat.lt_succ_self _).trans (clip_fit height _))
      (fun _ => (Nat.lt_succ_self _).trans (clip_fit height _))
      (fun _ => clip_fit height _) (fun _ => (Nat.lt_succ_self _).trans (clip_fit height _))
      (fun _ => (Nat.lt_succ_self _).trans (clip_fit height _))
      (fun _ => C.upperFit _) (fun _ => C.lowerFit _) (fun _ => keysR) foldedKeysC
      k₁ k₂ k₁ n₁ n₂ n₁ eligible₁ eligible₂ rL rR
      (fun a => (residual_addresses height terminal g.2 0 (headPrime (e*a)) [] ((rowWord (e*a)).drop 1)).1)
      (fun b => (residual_addresses height terminal g.2 (columnLevel n s (e*b)) 1 (columnWord n (e*b)) []).2)
  have unorm (a : ℕ) (_ : a∈R) : ‖u a‖ ≤ 1 := by
    simp [u,shortSign]
  have vnorm (b : ℕ) (hb : b∈T) : ‖v b‖ ≤ 1 := by
    change ‖((if columnGuard n (e*b) then longSign n (e*b)/w else 0 :ℝ):ℂ)‖ ≤ 1
    by_cases ok : columnGuard n (e*b)
    · rw [ite_eq_left ok,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos wp]
      have sign := longSign_abs height large (groupC b hb).1
      have mode : columnMode n (e*b) = g.1 := congrArg Prod.fst (groupC b hb).2
      rw [mode] at sign
      exact (div_le_one wp).mpr sign
    · simp [ok]
  have bound := masked u v unorm vnorm
  have exactPair (a : ℕ) (ha : a∈R) (b : ℕ) (hb : b∈T) :
      payoff n A B s terminal C (e*a) (e*b) = w * (u a * v b * G a b).re := by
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
    have parity : suffixMode n (e*b) = g.2 := congrArg Prod.snd (groupC b hb).2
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
          exact ordinary_keys theta height choices _ pivotOrd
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
    rw [maskEq]
    by_cases col : columnGuard n (e*b)
    · by_cases gate : pairTest n s terminal (C.upper (e*b)) (C.lower (e*b)) (e*a) (e*b)
      · simp only [payoff,tests,testAt,col,gate,true_and,ite_true,v,u,bit,one_mul,←Complex.ofReal_mul,
          mul_assoc,Complex.re_ofReal_mul,K,Complex.re_mul_ofReal,HeadTailCoefficient.signedAxes,
          shortSign,longSign]
        field_simp [wp.ne']
      · simp [payoff,tests,testAt,col,gate,bit]
    · simp [payoff,tests,testAt,col,v]
  have exactSum :
      foldGroup n A B s terminal k C e g = w * (∑ a∈R,∑ b∈T,u a*v b*G a b).re := by
    unfold foldGroup
    simp only [Complex.re_sum,mul_sum]
    apply sum_congr rfl
    intro a ha
    apply sum_congr rfl
    intro b hb
    exact exactPair a ha b hb
  rw [exactSum,abs_mul,abs_of_pos wp]
  exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans bound) wp.le

/-- Actual reciprocal energy of a fixed long quotient axis. -/
def reciprocalEnergy (I : Finset ℕ) : ℝ := ∑ c ∈ I, 1/(c:ℝ)^2

private theorem reciprocalEnergy_nonneg (I : Finset ℕ) : 0 ≤ reciprocalEnergy I :=
  sum_nonneg fun _ _ => by positivity

private theorem fee_nonneg {n e : ℕ} (height : 1000 ≤ logReference n) :
    0 ≤ tailFee e (comparisonCost (addressSize n)) := by
  have J0 := (HeadTailAddresses.padding height).nonneg
  unfold tailFee
  split <;> positivity

/-- Collect the four disjoint long-column energies before paying the
tail-mask price. The same statement holds at the identity divisor and
at every nonidentity fold. -/
theorem quotient_bound {n A B s e : ℕ} {terminal : ℕ → ℤ} {k : Cell}
    {includeEmpty : Bool}
    (theta : LegendreP2.DyadicPrimeMass.Theta4)
    (hn : 2 ≤ n) (ha : n^2 ≤ A) (hab : A ≤ B) (hb : B ≤ n^2+2*n) (wide : 2 ≤ B-A)
    (height : 1000 ≤ logReference n) (large : 3 ≤ cutoff n) (ep : 0 < e)
    (choices : ∀ p ∈ ordinarySet (reference n), ∃ w > 0, (terminal p,w) ∈ law p)
    (C : Cuts n includeEmpty) {E rho : ℝ} (rho0 : 0 ≤ rho)
    (degree : log ((2^k.1:ℕ):ℝ)+log ((2^k.2:ℕ):ℝ) ≤ (11/20:ℝ)*logReference n)
    (energy : reciprocalEnergy (dividedAxis (tailCols n terminal k includeEmpty) e) ≤ E)
    (density : ((dividedAxis (tailRows n terminal k) e).card:ℝ) ≤ rho*quotientBase (2^k.2) e) :
    |∑ g : Bool×Bool, foldGroup n A B s terminal k C e g| ≤
      1.644 * tailFee e (comparisonCost (addressSize n)) *
        quotientPrice n A B e (2^k.1) (2^k.2) E rho := by
  let Egroup (g : Bool×Bool) := reciprocalEnergy (dividedAxis (groupedCols n terminal k g includeEmpty) e)
  let J := tailFee e (comparisonCost (addressSize n))
  let M : ℕ := 2^k.1
  let N : ℕ := 2^k.2
  let price := quotientPrice n A B e M N 1 rho
  have E0 := (reciprocalEnergy_nonneg _).trans energy
  have price0 : 0 ≤ price := quotientPrice_nonneg n A B e M N 1 rho rho0
  have J0 : 0 ≤ J := fee_nonneg height
  have longSub (g : Bool×Bool) : groupedCols n terminal k g includeEmpty ⊆ tailCols n terminal k includeEmpty :=
    fun _ h => (mem_filter.mp h).1
  have estimates (g : Bool×Bool) :
      |foldGroup n A B s terminal k C e g| ≤
        modeWeight g.1 * (J * quotientPrice n A B e M N (Egroup g) rho) := by
    have raw := quotient_discrepancy (e:=e) (M:=M) (N:=N) hn ha hab hb wide height ep
      (by dsimp [M]; positivity) (by dsimp [N]; positivity)
      (groupedCols n terminal k g includeEmpty) (tailRows n terminal k)
      ((longSub g).trans (long_box large)) (short_box large)
      (fun x hx => long_odd large x (longSub g hx)) (short_odd large)
      degree (le_refl (Egroup g)) density rho0
    exact group_bound theta height large ep choices C g (quotientPrice_nonneg n A B e M N _ rho rho0) raw
  have distinct := HeadTailDisjointAudit.grouped_reciprocal_norm
    (dividedAxis (tailCols n terminal k includeEmpty) e) (fun g => dividedAxis (groupedCols n terminal k g includeEmpty) e)
    (fun z => label n (e*z)) (scale:=1) zero_le_one
    (fun g z hz => by
      obtain ⟨inside,same⟩ := group_member ep hz
      exact ⟨(mem_dividedAxis ep).mpr inside,same⟩)
  have combined : (∑ g : Bool×Bool, modeWeight g.1*sqrt (Egroup g)) ≤ 1.644*sqrt E := by
    exact (by simpa only [Egroup,reciprocalEnergy,one_mul] using distinct : _ ≤
      1.644*sqrt (reciprocalEnergy (dividedAxis (tailCols n terminal k includeEmpty) e))).trans
      (mul_le_mul_of_nonneg_left (sqrt_le_sqrt energy) (by norm_num))
  calc
    _ ≤ ∑ g : Bool×Bool, |foldGroup n A B s terminal k C e g| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ g : Bool×Bool, modeWeight g.1 * (J * quotientPrice n A B e M N (Egroup g) rho) :=
      sum_le_sum fun g _ => estimates g
    _ = (J*price) * ∑ g : Bool×Bool, modeWeight g.1*sqrt (Egroup g) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro g _
      rw [HeadTailKernelEnergy.quotient_energy n A B e M N rho (reciprocalEnergy_nonneg _)]
      dsimp only [price]
      ring
    _ ≤ (J*price)*(1.644*sqrt E) := mul_le_mul_of_nonneg_left combined (mul_nonneg J0 price0)
    _ = _ := by
      rw [HeadTailKernelEnergy.quotient_energy n A B e M N rho E0]
      dsimp only [J,price,M,N]
      ring

#print axioms folded_middle_nonempty
#print axioms foldGroup_strip_empty
#print axioms quotient_bound

#print axioms group_bound

#print axioms uniform_cuts
#print axioms piece_eq_folded

end
end OppermannP2.HeadTailTailBox
