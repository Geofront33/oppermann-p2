import JointPivotLowRows1000
import JointPivotRankTail
import PrimeReciprocalSquareVariable

/-! The near-box charge inequalities give one band containing every
ordinary factor of each active long column. -/
namespace OppermannP2.JointPivotColumnBand1000

open Finset Real
open LegendreP2.FullScore (Cell)
open LegendreP2.DyadicPrimeMass (Theta4)
open LegendreP2.NestedGeometry («after»)
open HeadTailPairDensity (primeBand mem_primeBand)
open TentTailCount (reference logReference cutoff)
open TailHeight (height2 height2_log)
open ScoreSievePhysicalPackets (mark columnWord)
open ScoreSievePhysicalAxes (allMarks markCoefficient)
open ScoreSievePhysical (mem_markedPrimes markWeight markWeight_bounds)
open ShiftedTailTransport (label guardedColumnAt)
open ActualMarkedIdentityBox (guardedEnergy guardedEnergy_le)
open HeadTailPhysicalCuts (columnMode suffixMode)
open D9Ray1230Assembly (admissibleTerminal Chart nonemptyCuts)
open JointPivotPhysical1077 (degree suffixDegree areaLoss roundingSlope chargeSlack quotientLog)
open JointPivotPhysical1000 (boundary gap center frozenWidth)
open D9SplitFold (columns_witnessed)
open PrimeReciprocalSquareVariable (factor)
open JointPivotRowDensity1000 (logLower)
open JointPivotLowRows1000 (passingCols shortLossSlot areaLossSlot)
open private long_read_at from ShiftedTailTransport
open private mark_dvd quotient_factors quotient_squarefree quotient_card_pos from OccupiedNarrowBandEnergy
open scoped Classical

noncomputable section

theorem height_floor {n : ℕ} (height : 1000 ≤ height2 n) :
    (1000*0.6931471803 : ℝ) ≤ logReference n := by
  have scaled := mul_le_mul_of_nonneg_right height (log_nonneg (by norm_num : (1:ℝ)≤2))
  rw [height2_log] at scaled
  linarith only [scaled,Real.log_two_gt_d9]

def logUpper (n : ℕ) (mode : Bool) (k l : ℕ) : ℝ :=
  (center mode+degree mode*frozenWidth k l)*logReference n

def longFloor (n : ℕ) (mode : Bool) (k l : ℕ) : ℝ :=
  (0.55-(gap+center mode)+min 0 ((k:ℝ)-l-1)/1000)*logReference n

def band (n : ℕ) (mode : Bool) (k l : ℕ) : Finset ℕ :=
  primeBand (logLower n mode k l) (logUpper n mode k l)

private theorem after_parity (state : Bool) (xs : List ℕ) :
    «after» state xs = if xs.length % 2 = 0 then state else !state := by
  induction xs generalizing state with
  | nil => simp [«after»]
  | cons x xs ih =>
    rw [show «after» state (x::xs)=«after» (!state) xs from rfl,ih,List.length_cons]
    by_cases even : xs.length % 2 = 0
    · have oddNext : (xs.length+1)%2 ≠ 0 := by omega
      simp [even,oddNext]
    · have evenNext : (xs.length+1)%2 = 0 := by omega
      simp [even,evenNext]

theorem suffix_parity {n c : ℕ} (sf : Squarefree c) :
    suffixMode n c =
      if (c/mark n c).primeFactors.card % 2=0 then !columnMode n c else columnMode n c := by
  have len : (columnWord n c).length = (c/mark n c).primeFactors.card := by
    unfold columnWord
    rw [length_sort,quotient_factors n c sf]
  unfold suffixMode
  rw [after_parity,len]
  split <;> simp

structure ColumnData (n c : ℕ) (x : Cell) (g : Bool×Bool) : Prop where
  column : Squarefree c
  legal : mark n c ∈ allMarks (reference n)
  position : (2^x.1:ℕ) ≤ c ∧ c ≤ 2*(2^x.1)
  divides : mark n c ∣ c
  quotient : Squarefree (c/mark n c)
  nonunit : 1 ≤ (c/mark n c).primeFactors.card
  logtag : (mark n c = 1) = (g.1 = false)
  parity : g.2 = if (c/mark n c).primeFactors.card % 2 = 0 then !g.1 else g.1
  factors : (c/mark n c).primeFactors ⊆ band n g.2 (shortLossSlot n x g.2) (areaLossSlot n x)
  long : longFloor n g.2 (shortLossSlot n x g.2) (areaLossSlot n x) ≤ log ((2^x.1:ℕ):ℝ)

/-- Read the actual physical factors and the lower long scale from a
retained column and one of its passing rows. -/
theorem column_data {n c s : ℕ} {terminal : ℕ → ℤ} {x : Cell}
    (height : 1000 ≤ height2 n) (large : 3 ≤ cutoff n) (choices : admissibleTerminal n terminal)
    (chart : Chart n) (retained : PivotRectangleSupport.RetainsTests n s boundary terminal x
      (nonemptyCuts (chart x s))) (g : Bool×Bool) (hc : c ∈ passingCols n s terminal x chart g) :
    ColumnData n c x g := by
  let k := shortLossSlot n x g.2
  let l := areaLossSlot n x
  have hg := mem_filter.mp (JointPivotLowRows1000.cols_subset n s terminal x chart g hc)
  have cTail := (mem_inter.mp (columns_witnessed hg.1)).1
  obtain ⟨ok,markLegal,coords,_,word⟩ := long_read_at large cTail
  have sf := ok.2
  have ⟨mode,m,rest,_,near⟩ := JointPivotLowRows1000.read_cols height large choices chart retained g hc
  have marked : columnMode n c = g.1 := congrArg Prod.fst hg.2
  have ratios : (2^x.1:ℕ) ≤ c ∧ c ≤ 2*(2^x.1) := ((mem_Ico.mp coords).imp_right Nat.le_of_lt)
  refine ⟨sf,markLegal,ratios,mark_dvd n c sf,quotient_squarefree n c sf,
    quotient_card_pos sf (word.resolve_left (by decide)),?_,?_,?_,?_⟩
  · rw [←marked]
    simp [columnMode,ScoreSievePhysicalAxes.markChecked]
  · exact mode.symm.trans (marked ▸ suffix_parity sf)
  · intro q hq
    have col : q ∈ columnWord n c := by
      rw [quotient_factors n c sf] at hq
      simpa [columnWord] using hq
    obtain ⟨lo,hi⟩ := near.band q (by simp [col])
    rw [mode] at lo hi
    apply mem_primeBand.mpr
    have qp := Nat.prime_of_mem_primeFactors hq
    exact ⟨qp,(le_log_iff_exp_le (Nat.cast_pos.mpr qp.pos)).mp lo,
      (log_le_iff_le_exp (Nat.cast_pos.mpr qp.pos)).mp hi⟩
  · have hp : 0 < height2 n := (by norm_num : (0:ℝ)<1000).trans_le height
    have lc := height2_log n
    have low := near.longFloor
    rw [mode] at low
    have lower := (le_div_iff₀ hp).mp low
    have scaled := mul_le_mul_of_nonneg_right lower (log_nonneg (by norm_num : (1:ℝ)≤2))
    rw [mul_assoc,lc] at scaled
    simpa only [longFloor,k,l,Nat.cast_pow,Nat.cast_ofNat,log_pow] using scaled

/-- Pay all sufficiently large unmarked ranks with one tail using the
uniform prime-square estimate for the distinguished ordinary prime. -/
theorem ordinary_energy {n s : ℕ} {terminal : ℕ → ℤ} {x : Cell} {mass : ℝ}
    (theta : Theta4) (height : 1000 ≤ height2 n) (large : 3 ≤ cutoff n)
    (choices : admissibleTerminal n terminal) (chart : Chart n)
    (retained : PivotRectangleSupport.RetainsTests n s boundary terminal x (nonemptyCuts (chart x s)))
    (mode : Bool) (rankMinusOne : ℕ) :
    let k := shortLossSlot n x mode
    let l := areaLossSlot n x
    let ell := logLower n mode k l
    let P := band n mode k l
    let A := passingCols n s terminal x chart (false,mode)
    4 ≤ ell → NarrowBandEnergy.harmonic P ≤ mass →
    (∀ m ∈ A, rankMinusOne+1 ≤ m.primeFactors.card) →
    4*((2^x.1:ℕ):ℝ)*guardedEnergy n boundary A ≤
      4*0.896^2*(exp mass*min mass (factor ell/ell)*mass^rankMinusOne/((rankMinusOne+1).factorial:ℝ)) := by
  intro k l ell P A ell4 massCap rankCap
  have ellPos : 0 < ell := by linarith only [ell4]
  have factor0 := PrimeReciprocalSquareVariable.factor_nonneg ellPos.le
  let M : ℝ := (2^x.1:ℕ)
  have data (c : ℕ) (hc : c∈A) := column_data height large choices chart retained (false,mode) hc
  have unit (c : ℕ) (hc : c∈A) : mark n c = 1 := by simpa using (data c hc).logtag
  have prime (q : ℕ) (hq : q∈P) : q.Prime := (mem_primeBand.mp hq).1
  have cap := JointPivotRankTail.ordinary_rank_tail (M:=M) (B:=factor ell/ell)
    (by unfold M; positivity) (by positivity) rankMinusOne massCap prime
    (fun c hc => ⟨by change ((2^x.1:ℕ):ℝ) ≤ _; exact_mod_cast (data c hc).position.1,
      by change (c:ℝ) ≤ 2*((2^x.1:ℕ):ℝ); exact_mod_cast (data c hc).position.2⟩)
    (fun c hc => (data c hc).column)
    (fun c hc => by simpa only [unit c hc,Nat.div_one] using (data c hc).factors)
    rankCap
  have moment : M*(∑ m∈A,1/(m:ℝ)^2) ≤
      exp mass*min mass (factor ell/ell)*mass^rankMinusOne/((rankMinusOne+1).factorial:ℝ) := by
    apply cap
    intro Y Ypos S sub span
    have support (p : ℕ) (hp : p∈S) :
        p.Prime ∧ Odd p ∧ Y≤(p:ℝ) ∧ (p:ℝ)≤2*Y ∧ ell≤log (p:ℝ) := by
      obtain ⟨pPrime,pLow,_⟩ := mem_primeBand.mp (sub hp)
      have logLow := (le_log_iff_exp_le (Nat.cast_pos.mpr pPrime.pos)).mpr pLow
      have odd : Odd p := by
        apply pPrime.odd_of_ne_two
        intro eq
        subst p
        have lowReal : ell ≤ log (2:ℝ) := by simpa only [Nat.cast_ofNat,ell] using logLow
        linarith only [ell4,lowReal,Real.log_two_lt_d9]
      exact ⟨pPrime,odd,(span p hp).1,(span p hp).2,logLow⟩
    have bound := PrimeReciprocalSquareVariable.sum_le Ypos ell4 theta S (fun p hp =>
      ⟨(support p hp).1,(support p hp).2.2⟩)
    exact bound.trans_eq (by ring)
  have raw := guardedEnergy_le n boundary A
  have same (c : ℕ) (hc : c∈A) :
      (|markCoefficient (reference n) (mark n c)|/(c:ℝ))^2 = 0.896^2*(1/(c:ℝ)^2) := by
    rw [unit c hc]
    norm_num [markCoefficient,div_pow]
    ring
  rw [sum_congr rfl same,←mul_sum] at raw
  change 4*M*guardedEnergy n boundary A ≤ _
  refine (mul_le_mul_of_nonneg_left raw (by unfold M; positivity)).trans ?_
  calc
    _ = (4*0.896^2)*(M*∑ m∈A,1/(m:ℝ)^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left moment (by norm_num)

def firstMarkedRank (mode : Bool) : ℕ := if mode then 1 else 2

def logMarkFloor (n : ℕ) (mode : Bool) (k l : ℕ) : ℝ :=
  max ((31/250:ℝ)*logReference n) (longFloor n mode k l-firstMarkedRank mode*logUpper n mode k l)

def taper (n : ℕ) (C : ℝ) : ℝ := 1-(263/125:ℝ)*C/logReference n

theorem marked_energy {n s : ℕ} {terminal : ℕ → ℤ} {x : Cell} {mass : ℝ}
    (theta : Theta4) (height : 1000 ≤ height2 n) (large : 3 ≤ cutoff n)
    (choices : admissibleTerminal n terminal) (chart : Chart n)
    (retained : PivotRectangleSupport.RetainsTests n s boundary terminal x (nonemptyCuts (chart x s)))
    (mode : Bool) :
    let k := shortLossSlot n x mode
    let l := areaLossSlot n x
    let P := band n mode k l
    let A := passingCols n s terminal x chart (true,mode)
    let C₁ := logMarkFloor n mode k l
    let C₂ := (31/250:ℝ)*logReference n
    let r := firstMarkedRank mode
    NarrowBandEnergy.harmonic P ≤ mass →
    4*((2^x.1:ℕ):ℝ)*guardedEnergy n boundary A ≤
      (2.004*(taper n C₁)^2/C₁)*(mass^r/(r.factorial:ℝ)) +
      (2.004*(taper n C₂)^2/C₂)*(mass^(r+2)/((r+2).factorial:ℝ)*exp mass) := by
  intro k l P A C₁ C₂ r massCap
  let M : ℝ := (2^x.1:ℕ)
  let L := logReference n
  have hL := height_floor height
  have lp : 0 < L := by unfold L; linarith only [hL]
  have cut : 77 ≤ C₂ := by dsimp [C₂]; linarith only [hL]
  have cut₁ : 77 ≤ C₁ := cut.trans (le_max_left _ _)
  have data (c : ℕ) (hc : c∈A) := column_data height large choices chart retained (true,mode) hc
  have nonunit (c : ℕ) (hc : c∈A) : mark n c ≠ 1 := by simpa using (data c hc).logtag
  have tag (c : ℕ) (hc : c∈A) : mark n c ∈ ScoreSievePhysical.markedPrimes L :=
    (mem_insert.mp (data c hc).legal).resolve_left (nonunit c hc)
  have low (c : ℕ) (hc : c∈A) : C₂ ≤ log (mark n c:ℝ) := by
    have prime := mem_markedPrimes.mp (tag c hc)
    simpa only [log_exp] using log_le_log (exp_pos _) prime.2.1
  have lead (c : ℕ) (hc : c∈A) (rank : (c/mark n c).primeFactors.card=r) :
      C₁ ≤ log (mark n c:ℝ) := by
    refine max_le (low c hc) ?_
    have all := data c hc
    have qpos : 0 < ((c/mark n c:ℕ):ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero all.quotient.ne_zero)
    have qlog := NarrowBandEnergy.log_upper_by_rank all.quotient all.factors
      (fun q hq => by
        obtain ⟨prime,_,top⟩ := mem_primeBand.mp hq
        simpa only [log_exp] using log_le_log (Nat.cast_pos.mpr prime.pos) top)
    have mpos : (0:ℝ) < M := by unfold M; positivity
    have left : M ≤ (c:ℝ) := by unfold M; exact_mod_cast all.position.1
    have product : (mark n c:ℝ)*((c/mark n c:ℕ):ℝ) = c := by exact_mod_cast Nat.mul_div_cancel' all.divides
    have logprod := log_mul (Nat.cast_ne_zero.mpr (mem_markedPrimes.mp (tag c hc)).1.ne_zero) qpos.ne'
    rw [product] at logprod
    rw [rank] at qlog
    have xlo := all.long.trans (log_le_log mpos left)
    change longFloor n mode k l-(r:ℝ)*logUpper n mode k l ≤ log (mark n c:ℝ)
    linarith only [qlog,logprod,xlo]
  have weight (c : ℕ) (hc : c∈A) (C : ℝ) (low : C ≤ log (mark n c:ℝ)) :
      |markWeight L (mark n c)| ≤ taper n C := by
    rw [abs_of_pos (markWeight_bounds lp (tag c hc)).1]
    change 1-(263/125:ℝ)*log (mark n c:ℝ)/L ≤ 1-(263/125:ℝ)*C/L
    exact sub_le_sub_left (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left low (by norm_num)) lp.le) _
  have ranks (c : ℕ) (hc : c∈A) :
      (c/mark n c).primeFactors.card=r ∨ r+2≤(c/mark n c).primeFactors.card := by
    have parity := (data c hc).parity
    have pos := (data c hc).nonunit
    by_cases h : (c/mark n c).primeFactors.card % 2=0
    · simp [h] at parity
      simp [r,firstMarkedRank,parity]
      omega
    · simp [h] at parity
      simp [r,firstMarkedRank,parity]
      omega
  have raw := JointPivotRankTail.marked_leading_and_tail (M:=M) (by unfold M; positivity)
    cut₁ cut theta (mark n) (markWeight L) r massCap
    (fun c hc => ⟨by unfold M; exact_mod_cast (data c hc).position.1,
      by unfold M; exact_mod_cast (data c hc).position.2,(mem_markedPrimes.mp (tag c hc)).1,(data c hc).divides⟩)
    (fun c hc => (data c hc).quotient) (fun c hc => (data c hc).factors) ranks
    (fun c hc rank => ⟨lead c hc rank,weight c hc _ (lead c hc rank)⟩)
    (fun c hc _ => ⟨low c hc,weight c hc _ (low c hc)⟩)
  have energy := guardedEnergy_le n boundary A
  have eq (c : ℕ) (hc : c∈A) :
      (|markCoefficient (reference n) (mark n c)|/(c:ℝ))^2 = (markWeight L (mark n c)/(c:ℝ))^2 := by
    rw [markCoefficient,ite_eq_right (nonunit c hc),abs_neg,abs_of_pos (markWeight_bounds lp (tag c hc)).1]
  rw [sum_congr rfl eq] at energy
  exact (mul_le_mul_of_nonneg_left energy (by unfold M; positivity : 0 ≤ 4*M)).trans raw

def upperRate (mode : Bool) (k l : ℕ) : ℝ := center mode+degree mode*frozenWidth k l

def lowerRate (mode : Bool) (k l : ℕ) : ℝ :=
  center mode-frozenWidth k l-EulerScoreLaw.delta/(1000*0.6931471803)

def floorRate (mode : Bool) (k l : ℕ) : ℝ :=
  0.55-(gap+center mode)+min 0 ((k:ℝ)-l-1)/1000

/-- Once the area loss exceeds the fixed rounding allowance, the
ordinary prime band depends on the difference of the two losses. -/
theorem frozen_width_of_area_loss {k l : ℕ} (large : 3 ≤ l) :
    frozenWidth k l =
      max JointPivotPhysical1077.roundingSlope
        (JointPivotPhysical1077.roundingSlope+((k:ℝ)-l+3)/1000) := by
  have largeR : (3:ℝ) ≤ l := by exact_mod_cast large
  unfold frozenWidth JointPivotUniformPhysical.frozenWidth
  rw [max_eq_right (by norm_num [JointPivotPhysical1077.roundingSlope]; linarith only [largeR]
    : 0 ≤ (l:ℝ)-2-JointPivotPhysical1077.roundingSlope*1000)]
  congr 1
  ring

theorem rates_eq_of_loss_difference (mode : Bool) {k l k' l' : ℕ} (large : 3 ≤ l) (large' : 3 ≤ l')
    (same : (k:ℤ)-l = (k':ℤ)-l') :
    lowerRate mode k l = lowerRate mode k' l' ∧
    upperRate mode k l = upperRate mode k' l' ∧ floorRate mode k l = floorRate mode k' l' := by
  have eq : (k:ℝ)-(l:ℝ)=(k':ℝ)-(l':ℝ) := by exact_mod_cast same
  have bandWidth : frozenWidth k l = frozenWidth k' l' := by
    rw [frozen_width_of_area_loss large,frozen_width_of_area_loss large',eq]
  simp only [lowerRate,upperRate,floorRate,bandWidth,eq,true_and]

/-- The first three area cells have only the short loss in their prime
band, and their long-axis lower rate is constant once k≥3. -/
theorem rates_eq_at_small_area (mode : Bool) {k l l' : ℕ} (short : 3 ≤ k) (small : l ≤ 2) (small' : l' ≤ 2) :
    lowerRate mode k l = lowerRate mode k l' ∧
    upperRate mode k l = upperRate mode k l' ∧ floorRate mode k l = floorRate mode k l' := by
  have kR : (3:ℝ) ≤ k := by exact_mod_cast short
  have same (j : ℕ) (small : j ≤ 2) :
      frozenWidth k j = max JointPivotPhysical1077.roundingSlope (((k:ℝ)+1)/1000) ∧
      floorRate mode k j = 0.55-(gap+center mode) := by
    have jR : (j:ℝ) ≤ 2 := by exact_mod_cast small
    constructor
    · unfold frozenWidth JointPivotUniformPhysical.frozenWidth
      rw [max_eq_left (by norm_num [JointPivotPhysical1077.roundingSlope]; linarith only [jR]
        : (j:ℝ)-2-JointPivotPhysical1077.roundingSlope*1000 ≤ 0),sub_zero]
    · unfold floorRate
      rw [min_eq_left (by linarith only [kR,jR] : (0:ℝ) ≤ (k:ℝ)-j-1),zero_div,add_zero]
  have ⟨w,f⟩ := same l small
  have ⟨w',f'⟩ := same l' small'
  simp only [lowerRate,upperRate,w,w',f,f',and_self]

def lossRepresentative (k l : ℕ) : ℕ×ℕ :=
  if l<3 then (k,if 3≤k then 0 else l) else (k+3-l,max 3 (l-k))

theorem rates_eq_representative (mode : Bool) (k l : ℕ) :
    let p := lossRepresentative k l
    lowerRate mode k l = lowerRate mode p.1 p.2 ∧
    upperRate mode k l = upperRate mode p.1 p.2 ∧ floorRate mode k l = floorRate mode p.1 p.2 := by
  dsimp only
  unfold lossRepresentative
  by_cases few : l<3
  · rw [ite_eq_left few]
    by_cases enough : 3≤k
    · exact (by simpa only [ite_eq_left enough] using
        rates_eq_at_small_area mode enough (show l≤2 by omega) (show 0≤2 by decide))
    · simp [ite_eq_right enough]
  · rw [ite_eq_right few]
    apply rates_eq_of_loss_difference mode (by omega) (le_max_left _ _)
    by_cases fit : l≤k+3
    · rw [max_eq_left (show l-k≤3 by omega)]
      omega
    · rw [max_eq_right (show 3≤l-k by omega)]
      omega

#print axioms rates_eq_representative
def ordinaryRank (mode : Bool) (k l : ℕ) : ℕ :=
  let a := max 1 ⌈floorRate mode k l/upperRate mode k l⌉₊
  if (a%2=0 ↔ mode=true) then a else a+1

theorem ordinary_rank_pos (mode : Bool) (k l : ℕ) : 0 < ordinaryRank mode k l := by
  unfold ordinaryRank
  dsimp only
  split <;> omega

private theorem upperRate_pos (mode : Bool) (k l : ℕ) : 0 < upperRate mode k l := by
  have w0 : 0 ≤ frozenWidth k l :=
    (by norm_num [JointPivotPhysical1077.roundingSlope] : 0 ≤ JointPivotPhysical1077.roundingSlope).trans (le_max_left _ _)
  unfold upperRate
  cases mode <;> norm_num [center,JointPivotUniformPhysical.center,JointPivotUniformPhysical.gap,degree,boundary,degree] <;> linarith only [w0]

theorem ordinary_rank_le {n s : ℕ} {terminal : ℕ → ℤ} {x : Cell}
    (height : 1000 ≤ height2 n) (large : 3 ≤ cutoff n)
    (choices : admissibleTerminal n terminal) (chart : Chart n)
    (retained : PivotRectangleSupport.RetainsTests n s boundary terminal x (nonemptyCuts (chart x s)))
    (mode : Bool) {c : ℕ} (hc : c∈passingCols n s terminal x chart (false,mode)) :
    ordinaryRank mode (shortLossSlot n x mode) (areaLossSlot n x) ≤ c.primeFactors.card := by
  let k := shortLossSlot n x mode
  let l := areaLossSlot n x
  let L := logReference n
  let r := c.primeFactors.card
  have hL := height_floor height
  have lp : 0 < L := by unfold L; linarith only [hL]
  have data := column_data height large choices chart retained (false,mode) hc
  have unmarked : mark n c=1 := by simpa using data.logtag
  have bound : c.primeFactors ⊆ band n mode k l := by simpa only [unmarked,Nat.div_one] using data.factors
  have cUp := NarrowBandEnergy.log_upper_by_rank data.column bound (fun q hq => by
    obtain ⟨prime,_,top⟩ := mem_primeBand.mp hq
    simpa only [log_exp] using log_le_log (Nat.cast_pos.mpr prime.pos) top)
  have Mle : ((2^x.1:ℕ):ℝ) ≤ (c:ℝ) := Nat.cast_le.mpr data.position.1
  have cDown := data.long.trans (log_le_log (by positivity) Mle)
  have range : floorRate mode k l*L ≤ (r:ℝ)*(upperRate mode k l*L) := cDown.trans cUp
  have r0 : 1 ≤ r := by simpa only [r,unmarked,Nat.div_one] using data.nonunit
  have parity : (r%2=0 ↔ mode=true) := by
    have h := data.parity
    rw [unmarked,Nat.div_one] at h
    change mode = (if r%2=0 then true else false) at h
    cases mode
    · constructor
      · intro he
        rw [ite_eq_left he] at h
        cases h
      · intro bad
        cases bad
    · constructor
      · intro _
        rfl
      · intro _
        by_contra! he
        rw [ite_eq_right he] at h
        cases h
  let a := max 1 ⌈floorRate mode k l/upperRate mode k l⌉₊
  have aLe : a ≤ r := by
    apply max_le r0
    apply Nat.ceil_le.mpr
    apply (div_le_iff₀ (upperRate_pos mode k l)).mpr
    apply le_of_mul_le_mul_of_pos_right _ lp
    linarith only [range,show (r:ℝ)*upperRate mode k l*L=(r:ℝ)*(upperRate mode k l*L) by ring]
  change (if (a%2=0 ↔ mode=true) then a else a+1) ≤ r
  split
  · exact aLe
  · rename_i other
    have ne : a ≠ r := fun e => other (e ▸ parity)
    omega

def logAnchor : ℝ := 1000*0.6931471803

theorem lower_log_le {n : ℕ} (height : 1000 ≤ height2 n) (mode : Bool) (k l : ℕ)
    (lower0 : 0 ≤ lowerRate mode k l) :
    lowerRate mode k l*logAnchor ≤ logLower n mode k l := by
  let L := logReference n
  have Llo := height_floor height
  have lp : 0 < L := by unfold L; linarith only [Llo]
  have e0 : 0 ≤ EulerScoreLaw.delta := by norm_num [EulerScoreLaw.delta]
  have δ := div_le_div_of_nonneg_left e0 (by norm_num : (0:ℝ)<1000*0.6931471803)
    (mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (by norm_num : (0:ℝ) ≤ 1000))
  calc
    _ ≤ lowerRate mode k l*L := mul_le_mul_of_nonneg_left Llo lower0
    _ ≤ _ := mul_le_mul_of_nonneg_right (sub_le_sub_left δ _) lp.le

/-- A band mass involves only the frozen logarithmic rates and the
height floor, so it is quoted once for all larger heights. -/
theorem frozen_mass {n : ℕ} (theta : Theta4) (height : 1000 ≤ height2 n)
    (mode : Bool) (k l : ℕ) (legal : 4 ≤ lowerRate mode k l*logAnchor) :
    NarrowBandEnergy.harmonic (band n mode k l) ≤
      log (upperRate mode k l/lowerRate mode k l) +
        ExplicitPrimeEstimates.reciprocalRadius (lowerRate mode k l*logAnchor)+
        exp (-(lowerRate mode k l*logAnchor)) := by
  let L := logReference n
  have lp : 0 < L := by
    have h := height_floor height
    unfold L
    linarith only [h]
  have lowerp : 0 < lowerRate mode k l :=
    pos_of_mul_pos_left ((by norm_num : (0:ℝ)<4).trans_le legal) (by norm_num [logAnchor])
  have w0 : 0 ≤ frozenWidth k l :=
    (by norm_num [JointPivotPhysical1077.roundingSlope] : 0 ≤ JointPivotPhysical1077.roundingSlope).trans (le_max_left _ _)
  have d0 : 0 ≤ degree mode := by cases mode <;> norm_num [degree]
  have bw : logLower n mode k l ≤ logUpper n mode k l := by
    unfold logLower logUpper
    have e0 : 0 ≤ EulerScoreLaw.delta := by norm_num [EulerScoreLaw.delta]
    have off0 : 0 ≤ EulerScoreLaw.delta/(1000*log (2:ℝ)) := by positivity
    exact mul_le_mul_of_nonneg_right (by linarith only [w0,mul_nonneg d0 w0,off0]) lp.le
  have anchor := lower_log_le height mode k l lowerp.le
  have ellPos : 0 < logLower n mode k l := (by norm_num : (0:ℝ)<4).trans_le (legal.trans anchor)
  have b₀ : lowerRate mode k l*L ≤ logLower n mode k l := by
    have e0 : 0 ≤ EulerScoreLaw.delta := by norm_num [EulerScoreLaw.delta]
    have δ := div_le_div_of_nonneg_left e0 (by norm_num : (0:ℝ)<1000*0.6931471803)
      (mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (by norm_num : (0:ℝ) ≤ 1000))
    exact mul_le_mul_of_nonneg_right (sub_le_sub_left δ _) lp.le
  have ratio : logUpper n mode k l/logLower n mode k l ≤ upperRate mode k l/lowerRate mode k l := by
    calc
      _ ≤ logUpper n mode k l/(lowerRate mode k l*L) :=
        div_le_div_of_nonneg_left (by exact (mul_pos (upperRate_pos mode k l) lp).le)
          (mul_pos lowerp lp) b₀
      _ = _ := by change (upperRate mode k l*L)/(lowerRate mode k l*L) = _; rw [mul_div_mul_right _ _ lp.ne']
  exact OccupiedNarrowBandEnergy.band_harmonic_frozen theta legal anchor bw ratio

def rawMass (mode : Bool) (k l : ℕ) : ℝ :=
  log (upperRate mode k l/lowerRate mode k l) +
    ExplicitPrimeEstimates.reciprocalRadius (lowerRate mode k l*logAnchor)+
    exp (-(lowerRate mode k l*logAnchor))

def ordinaryMoment (mode : Bool) (k l : ℕ) (mass : ℝ) : ℝ :=
  let r := ordinaryRank mode k l
  exp mass*min mass (factor (lowerRate mode k l*logAnchor)/(lowerRate mode k l*logAnchor))*mass^(r-1)/(r.factorial:ℝ)

def markRate (mode : Bool) (k l : ℕ) : ℝ :=
  max (31/250:ℝ) (floorRate mode k l-firstMarkedRank mode*upperRate mode k l)

def markCost (rate : ℝ) : ℝ := 2.004*(1-(263/125:ℝ)*rate)^2/(rate*logAnchor)

def markedMoment (mode : Bool) (k l : ℕ) (mass : ℝ) : ℝ :=
  let r := firstMarkedRank mode
  markCost (markRate mode k l)*(mass^r/(r.factorial:ℝ)) +
    markCost (31/250)*(mass^(r+2)/((r+2).factorial:ℝ)*exp mass)

theorem frozen_quotes_eq_representative (mode : Bool) (k l : ℕ) (mass : ℝ) :
    let p := lossRepresentative k l
    rawMass mode k l = rawMass mode p.1 p.2 ∧
    ordinaryMoment mode k l mass = ordinaryMoment mode p.1 p.2 mass ∧
    markedMoment mode k l mass = markedMoment mode p.1 p.2 mass := by
  let p := lossRepresentative k l
  obtain ⟨lo,hi,fl⟩ := rates_eq_representative mode k l
  have sameRank : ordinaryRank mode k l = ordinaryRank mode p.1 p.2 := by
    unfold ordinaryRank
    rw [hi,fl]
  have markRank : markRate mode k l = markRate mode p.1 p.2 := by unfold markRate; rw [hi,fl]
  exact ⟨by unfold rawMass; rw [lo,hi],
    by unfold ordinaryMoment; rw [lo,sameRank],by unfold markedMoment; rw [markRank]⟩

#print axioms frozen_quotes_eq_representative

/-- The actual column energy now depends only on the fixed two-loss
coordinates and one upper quote for the common ordinary prime mass. -/
theorem frozen_energies {n s : ℕ} {terminal : ℕ → ℤ} {x : Cell} {mass : ℝ}
    (theta : Theta4) (height : 1000 ≤ height2 n) (large : 3 ≤ cutoff n)
    (choices : admissibleTerminal n terminal) (chart : Chart n)
    (retained : PivotRectangleSupport.RetainsTests n s boundary terminal x (nonemptyCuts (chart x s)))
    (mode : Bool) :
    let k := shortLossSlot n x mode
    let l := areaLossSlot n x
    4 ≤ lowerRate mode k l*logAnchor → rawMass mode k l ≤ mass →
    4*((2^x.1:ℕ):ℝ)*guardedEnergy n boundary (passingCols n s terminal x chart (false,mode)) ≤
        4*0.896^2*ordinaryMoment mode k l mass ∧
    4*((2^x.1:ℕ):ℝ)*guardedEnergy n boundary (passingCols n s terminal x chart (true,mode)) ≤
        markedMoment mode k l mass := by
  intro k l legal massBound
  let L := logReference n
  let ell := logLower n mode k l
  let lower := lowerRate mode k l*logAnchor
  let r := ordinaryRank mode k l
  let j := firstMarkedRank mode
  let C₁ := logMarkFloor n mode k l
  let C₂ := (31/250:ℝ)*L
  let rate := markRate mode k l
  have rp : 0 < r := ordinary_rank_pos mode k l
  have rEq : r-1+1=r := by omega
  have Llo : logAnchor ≤ L := height_floor height
  have Lp : 0 < L := (by norm_num [logAnchor] : 0 < logAnchor).trans_le Llo
  have lowerp : 0 < lower := (by norm_num : (0:ℝ)<4).trans_le legal
  have lowerRatep : 0 < lowerRate mode k l := pos_of_mul_pos_left lowerp (by norm_num [logAnchor])
  have ellBound : lower ≤ ell := lower_log_le height mode k l lowerRatep.le
  have massCap := (frozen_mass theta height mode k l legal).trans massBound
  have mass0 : 0 ≤ mass := (by unfold NarrowBandEnergy.harmonic; positivity
    : 0 ≤ NarrowBandEnergy.harmonic (band n mode k l)).trans massCap
  constructor
  · have raw := ordinary_energy theta height large choices chart retained mode (r-1) (legal.trans ellBound) massCap
      (fun c hc => by rw [rEq]; exact ordinary_rank_le height large choices chart retained mode hc)
    rw [rEq] at raw
    refine raw.trans ?_
    have q : factor ell/ell ≤ factor lower/lower := PrimeReciprocalSquareVariable.scaled_antitone
      (by linarith only [legal]) ellBound
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 4*0.896^2)
    change exp mass*min mass (factor ell/ell)*mass^(r-1)/(r.factorial:ℝ) ≤
      exp mass*min mass (factor lower/lower)*mass^(r-1)/(r.factorial:ℝ)
    gcongr
  · have raw := marked_energy theta height large choices chart retained mode massCap
    have Eq₁ : C₁ = rate*L := by
      unfold C₁ logMarkFloor rate markRate longFloor logUpper L floorRate upperRate
      rw [max_mul_of_nonneg _ _ Lp.le]
      congr 1
      ring
    have Eq₂ : C₂ = (31/250:ℝ)*L := rfl
    have pay {C ρ : ℝ} (cp : 0 < ρ) (same : C=ρ*L) :
        2.004*(taper n C)^2/C ≤ markCost ρ := by
      have tap : taper n C=1-(263/125:ℝ)*ρ := by
        unfold taper
        rw [same,←mul_assoc,mul_div_cancel_right₀ _ Lp.ne']
      rw [tap,same]
      unfold markCost
      exact div_le_div_of_nonneg_left (by positivity) (mul_pos cp (by norm_num [logAnchor]))
        (mul_le_mul_of_nonneg_left Llo cp.le)
    have rateP : 0 < rate := (by norm_num : (0:ℝ)<31/250).trans_le (le_max_left _ _)
    have pay₁ := pay rateP Eq₁
    have pay₂ := pay (by norm_num : (0:ℝ)<31/250) Eq₂
    refine raw.trans ?_
    change (2.004*(taper n C₁)^2/C₁)*(mass^j/(j.factorial:ℝ))+
      (2.004*(taper n C₂)^2/C₂)*(mass^(j+2)/((j+2).factorial:ℝ)*exp mass) ≤ _
    unfold markedMoment
    exact add_le_add (mul_le_mul_of_nonneg_right pay₁ (by positivity))
      (mul_le_mul_of_nonneg_right pay₂ (by positivity))

theorem lower_rate_at_short_slot (mode : Bool) {k : ℕ}
    (small : k < JointPivotSmoothRatio1000.shortLimit mode) (l : ℕ) :
    4 ≤ lowerRate mode k l*logAnchor := by
  have w : frozenWidth k l ≤ ((k:ℝ)+1)/1000 := by
    unfold frozenWidth JointPivotUniformPhysical.frozenWidth
    apply max_le
    · have k0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
      unfold JointPivotPhysical1077.roundingSlope
      linarith only [k0]
    · apply div_le_div_of_nonneg_right _ (by norm_num)
      exact sub_le_self _ (le_max_left _ _)
  have kc : ((k:ℝ)+1) ≤ JointPivotSmoothRatio1000.shortLimit mode := by
    exact_mod_cast Nat.succ_le_of_lt small
  have scale : 0 ≤ logAnchor := by norm_num [logAnchor]
  have scaled := mul_le_mul_of_nonneg_right w scale
  have step := mul_le_mul_of_nonneg_right kc (show 0 ≤ logAnchor/1000 by positivity)
  unfold lowerRate
  cases mode <;> norm_num [center,JointPivotUniformPhysical.center,JointPivotUniformPhysical.gap,degree,boundary,JointPivotSmoothRatio1000.shortLimit,logAnchor,EulerScoreLaw.delta] at scaled step ⊢ <;>
    linarith only [scaled,step]

#print axioms lower_rate_at_short_slot
#print axioms frozen_energies
#print axioms ordinary_rank_le
#print axioms frozen_mass
#print axioms marked_energy
#print axioms ordinary_energy
#print axioms column_data

end
end OppermannP2.JointPivotColumnBand1000
