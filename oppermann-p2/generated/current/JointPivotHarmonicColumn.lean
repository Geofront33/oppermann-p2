import JointPivotHarmonicMasks
import JointPivotColumnBand1000
import JointPivotRankTail
import PrimeReciprocalSquareVariable

/-! The near-box charge inequalities give one band containing every
ordinary factor of each active long column. -/
namespace OppermannP2.JointPivotHarmonicColumn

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
open JointPivotUniformPhysical (gap center frozenWidth)
open D9SplitFold (columns_witnessed)
open PrimeReciprocalSquareVariable (factor)
open JointPivotHarmonicRows (logLowerAt)
open JointPivotHarmonicMasks (shortSlot areaSlot passingCols pair_data log_one)
open JointPivotColumnBand1000 (suffix_parity)
open private long_read_at from ShiftedTailTransport
open private mark_dvd quotient_factors quotient_squarefree quotient_card_pos from OccupiedNarrowBandEnergy
open scoped Classical

noncomputable section

theorem height_floor {n : ℕ} {anchor : ℝ} (ap : 0 ≤ anchor) (height : anchor ≤ height2 n) :
    (anchor*0.6931471803 : ℝ) ≤ logReference n := by
  have scaled := mul_le_mul_of_nonneg_right height (log_nonneg (by norm_num : (1:ℝ)≤2))
  rw [height2_log] at scaled
  have e := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le ap
  linarith only [scaled,e]

def logUpper (b anchor : ℝ) (n : ℕ) (mode : Bool) (k l : ℕ) : ℝ :=
  (center b mode+degree mode*frozenWidth anchor k l)*logReference n

def longFloor (b anchor : ℝ) (n : ℕ) (mode : Bool) (k l : ℕ) : ℝ :=
  (0.55-(gap b+center b mode)+min 0 ((k:ℝ)-l-1)/anchor)*logReference n

def band (b anchor : ℝ) (n : ℕ) (mode : Bool) (k l : ℕ) : Finset ℕ :=
  primeBand (logLowerAt b anchor n mode k l) (logUpper b anchor n mode k l)

structure ColumnData (b anchor : ℝ) (n c : ℕ) (x : Cell) (g : Bool×Bool) : Prop where
  column : Squarefree c
  legal : mark n c ∈ allMarks (reference n)
  position : (2^x.1:ℕ) ≤ c ∧ c ≤ 2*(2^x.1)
  divides : mark n c ∣ c
  quotient : Squarefree (c/mark n c)
  nonunit : 1 ≤ (c/mark n c).primeFactors.card
  logtag : (mark n c = 1) = (g.1 = false)
  parity : g.2 = if (c/mark n c).primeFactors.card % 2 = 0 then !g.1 else g.1
  factors : (c/mark n c).primeFactors ⊆ band b anchor n g.2 (shortSlot b n x g.2) (areaSlot n x)
  long : longFloor b anchor n g.2 (shortSlot b n x g.2) (areaSlot n x) ≤ log ((2^x.1:ℕ):ℝ)

/-- Read the actual physical factors and the lower long scale from a
retained column and one of its passing rows. -/
theorem column_data {n c s : ℕ} {b anchor : ℝ} {terminal : ℕ → ℤ} {x : Cell}
    (start : 980 ≤ anchor) (height : anchor ≤ height2 n) (large : 3 ≤ cutoff n) (choices : admissibleTerminal n terminal)
    (chart : Chart n) (retained : PivotRectangleSupport.RetainsTests n s b terminal x
      (nonemptyCuts (chart x s))) (g : Bool×Bool) (hc : c ∈ passingCols n s b terminal x chart g) :
    ColumnData b anchor n c x g := by
  let k := shortSlot b n x g.2
  let l := areaSlot n x
  obtain ⟨col,m,rowMem,pass⟩ := mem_filter.mp hc
  have hg := mem_filter.mp col
  have cTail := (mem_inter.mp (columns_witnessed hg.1)).1
  obtain ⟨ok,markLegal,coords,_,word⟩ := long_read_at large cTail
  have sf := ok.2
  obtain ⟨_,mode,rest,near⟩ := pair_data start height large choices chart retained g rowMem col pass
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
  · have hp : 0 < height2 n := (by norm_num : (0:ℝ)<980).trans_le (start.trans height)
    have lc := height2_log n
    have low := near.longFloor
    rw [mode] at low
    have lower := (le_div_iff₀ hp).mp low
    have scaled := mul_le_mul_of_nonneg_right lower (log_nonneg (by norm_num : (1:ℝ)≤2))
    rw [mul_assoc,lc] at scaled
    simpa only [longFloor,k,l,Nat.cast_pow,Nat.cast_ofNat,log_pow] using scaled

/-- Pay all sufficiently large unmarked ranks with one tail using the
uniform prime-square estimate for the distinguished ordinary prime. -/
theorem ordinary_energy {n s : ℕ} {b anchor : ℝ} {terminal : ℕ → ℤ} {x : Cell} {mass : ℝ}
    (theta : Theta4) (start : 980 ≤ anchor) (height : anchor ≤ height2 n) (large : 3 ≤ cutoff n)
    (choices : admissibleTerminal n terminal) (chart : Chart n)
    (retained : PivotRectangleSupport.RetainsTests n s b terminal x (nonemptyCuts (chart x s)))
    (mode : Bool) (rankMinusOne : ℕ) :
    let k := shortSlot b n x mode
    let l := areaSlot n x
    let ell := logLowerAt b anchor n mode k l
    let P := band b anchor n mode k l
    let A := passingCols n s b terminal x chart (false,mode)
    4 ≤ ell → NarrowBandEnergy.harmonic P ≤ mass →
    (∀ m ∈ A, rankMinusOne+1 ≤ m.primeFactors.card) →
    4*((2^x.1:ℕ):ℝ)*guardedEnergy n b A ≤
      4*0.896^2*(exp mass*min mass (factor ell/ell)*mass^rankMinusOne/((rankMinusOne+1).factorial:ℝ)) := by
  intro k l ell P A ell4 massCap rankCap
  have ellPos : 0 < ell := by linarith only [ell4]
  have factor0 := PrimeReciprocalSquareVariable.factor_nonneg ellPos.le
  let M : ℝ := (2^x.1:ℕ)
  have data (c : ℕ) (hc : c∈A) := column_data start height large choices chart retained (false,mode) hc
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
  have raw := guardedEnergy_le n b A
  have same (c : ℕ) (hc : c∈A) :
      (|markCoefficient (reference n) (mark n c)|/(c:ℝ))^2 = 0.896^2*(1/(c:ℝ)^2) := by
    rw [unit c hc]
    norm_num [markCoefficient,div_pow]
    ring
  rw [sum_congr rfl same,←mul_sum] at raw
  change 4*M*guardedEnergy n b A ≤ _
  refine (mul_le_mul_of_nonneg_left raw (by unfold M; positivity)).trans ?_
  calc
    _ = (4*0.896^2)*(M*∑ m∈A,1/(m:ℝ)^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left moment (by norm_num)

def firstMarkedRank (mode : Bool) : ℕ := if mode then 1 else 2

def logMarkFloor (b anchor : ℝ) (n : ℕ) (mode : Bool) (k l : ℕ) : ℝ :=
  max ((31/250:ℝ)*logReference n) (longFloor b anchor n mode k l-firstMarkedRank mode*logUpper b anchor n mode k l)

def taper (n : ℕ) (C : ℝ) : ℝ := 1-(263/125:ℝ)*C/logReference n

theorem marked_energy {n s : ℕ} {b anchor : ℝ} {terminal : ℕ → ℤ} {x : Cell} {mass : ℝ}
    (theta : Theta4) (start : 980 ≤ anchor) (height : anchor ≤ height2 n) (large : 3 ≤ cutoff n)
    (choices : admissibleTerminal n terminal) (chart : Chart n)
    (retained : PivotRectangleSupport.RetainsTests n s b terminal x (nonemptyCuts (chart x s)))
    (mode : Bool) :
    let k := shortSlot b n x mode
    let l := areaSlot n x
    let P := band b anchor n mode k l
    let A := passingCols n s b terminal x chart (true,mode)
    let C₁ := logMarkFloor b anchor n mode k l
    let C₂ := (31/250:ℝ)*logReference n
    let r := firstMarkedRank mode
    NarrowBandEnergy.harmonic P ≤ mass →
    4*((2^x.1:ℕ):ℝ)*guardedEnergy n b A ≤
      (2.004*(taper n C₁)^2/C₁)*(mass^r/(r.factorial:ℝ)) +
      (2.004*(taper n C₂)^2/C₂)*(mass^(r+2)/((r+2).factorial:ℝ)*exp mass) := by
  intro k l P A C₁ C₂ r massCap
  let M : ℝ := (2^x.1:ℕ)
  let L := logReference n
  have ap : 0 < anchor := (by norm_num : (0 : ℝ) < 980).trans_le start
  have hL := height_floor ((by norm_num : (0:ℝ) ≤ 980).trans start) height
  have lp : 0 < L := zero_lt_one.trans_le (log_one start height)
  have h980 := mul_le_mul_of_nonneg_right start (by norm_num : (0 : ℝ) ≤ 0.6931471803)
  have cut : 77 ≤ C₂ := by dsimp [C₂]; linarith only [hL,h980]
  have cut₁ : 77 ≤ C₁ := cut.trans (le_max_left _ _)
  have data (c : ℕ) (hc : c∈A) := column_data start height large choices chart retained (true,mode) hc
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
    change longFloor b anchor n mode k l-(r:ℝ)*logUpper b anchor n mode k l ≤ log (mark n c:ℝ)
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
  have energy := guardedEnergy_le n b A
  have eq (c : ℕ) (hc : c∈A) :
      (|markCoefficient (reference n) (mark n c)|/(c:ℝ))^2 = (markWeight L (mark n c)/(c:ℝ))^2 := by
    rw [markCoefficient,ite_eq_right (nonunit c hc),abs_neg,abs_of_pos (markWeight_bounds lp (tag c hc)).1]
  rw [sum_congr rfl eq] at energy
  exact (mul_le_mul_of_nonneg_left energy (by unfold M; positivity : 0 ≤ 4*M)).trans raw

def upperRate (b anchor : ℝ) (mode : Bool) (k l : ℕ) : ℝ := center b mode+degree mode*frozenWidth anchor k l

def lowerRate (b anchor : ℝ) (mode : Bool) (k l : ℕ) : ℝ :=
  center b mode-frozenWidth anchor k l-EulerScoreLaw.delta/(anchor*0.6931471803)

def floorRate (b anchor : ℝ) (mode : Bool) (k l : ℕ) : ℝ :=
  0.55-(gap b+center b mode)+min 0 ((k:ℝ)-l-1)/anchor

def ordinaryRank (b anchor : ℝ) (mode : Bool) (k l : ℕ) : ℕ :=
  let a := max 1 ⌈floorRate b anchor mode k l/upperRate b anchor mode k l⌉₊
  if (a%2=0 ↔ mode=true) then a else a+1

theorem ordinary_rank_pos (b anchor : ℝ) (mode : Bool) (k l : ℕ) : 0 < ordinaryRank b anchor mode k l := by
  unfold ordinaryRank
  dsimp only
  split <;> omega

private theorem upperRate_pos {b anchor : ℝ} (bg : b < 0.55) (mode : Bool) (k l : ℕ) : 0 < upperRate b anchor mode k l := by
  have w0 : 0 ≤ frozenWidth anchor k l :=
    (by norm_num [JointPivotPhysical1077.roundingSlope] : 0 ≤ JointPivotPhysical1077.roundingSlope).trans (le_max_left _ _)
  unfold upperRate
  cases mode <;> norm_num [center,JointPivotUniformPhysical.center,JointPivotUniformPhysical.gap,degree] <;> linarith only [w0,bg]

theorem ordinary_rank_le {n s : ℕ} {b anchor : ℝ} {terminal : ℕ → ℤ} {x : Cell}
    (bg : b < 0.55) (start : 980 ≤ anchor) (height : anchor ≤ height2 n) (large : 3 ≤ cutoff n)
    (choices : admissibleTerminal n terminal) (chart : Chart n)
    (retained : PivotRectangleSupport.RetainsTests n s b terminal x (nonemptyCuts (chart x s)))
    (mode : Bool) {c : ℕ} (hc : c∈passingCols n s b terminal x chart (false,mode)) :
    ordinaryRank b anchor mode (shortSlot b n x mode) (areaSlot n x) ≤ c.primeFactors.card := by
  let k := shortSlot b n x mode
  let l := areaSlot n x
  let L := logReference n
  let r := c.primeFactors.card
  have ap : 0 < anchor := (by norm_num : (0 : ℝ) < 980).trans_le start
  have hL := height_floor ((by norm_num : (0:ℝ) ≤ 980).trans start) height
  have lp : 0 < L := zero_lt_one.trans_le (log_one start height)
  have data := column_data start height large choices chart retained (false,mode) hc
  have unmarked : mark n c=1 := by simpa using data.logtag
  have bound : c.primeFactors ⊆ band b anchor n mode k l := by simpa only [unmarked,Nat.div_one] using data.factors
  have cUp := NarrowBandEnergy.log_upper_by_rank data.column bound (fun q hq => by
    obtain ⟨prime,_,top⟩ := mem_primeBand.mp hq
    simpa only [log_exp] using log_le_log (Nat.cast_pos.mpr prime.pos) top)
  have Mle : ((2^x.1:ℕ):ℝ) ≤ (c:ℝ) := Nat.cast_le.mpr data.position.1
  have cDown := data.long.trans (log_le_log (by positivity) Mle)
  have range : floorRate b anchor mode k l*L ≤ (r:ℝ)*(upperRate b anchor mode k l*L) := cDown.trans cUp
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
  let a := max 1 ⌈floorRate b anchor mode k l/upperRate b anchor mode k l⌉₊
  have aLe : a ≤ r := by
    apply max_le r0
    apply Nat.ceil_le.mpr
    apply (div_le_iff₀ (upperRate_pos bg mode k l)).mpr
    apply le_of_mul_le_mul_of_pos_right _ lp
    linarith only [range,show (r:ℝ)*upperRate b anchor mode k l*L=(r:ℝ)*(upperRate b anchor mode k l*L) by ring]
  change (if (a%2=0 ↔ mode=true) then a else a+1) ≤ r
  split
  · exact aLe
  · rename_i other
    have ne : a ≠ r := fun e => other (e ▸ parity)
    omega

def logAnchor (anchor : ℝ) : ℝ := anchor*0.6931471803

theorem lower_log_le {n : ℕ} {b anchor : ℝ} (start : 980 ≤ anchor) (height : anchor ≤ height2 n) (mode : Bool) (k l : ℕ)
    (lower0 : 0 ≤ lowerRate b anchor mode k l) :
    lowerRate b anchor mode k l*logAnchor anchor ≤ logLowerAt b anchor n mode k l := by
  let L := logReference n
  have ap : 0 < anchor := (by norm_num : (0 : ℝ) < 980).trans_le start
  have Llo := height_floor ((by norm_num : (0:ℝ) ≤ 980).trans start) height
  have lp : 0 < L := zero_lt_one.trans_le (log_one start height)
  have e0 : 0 ≤ EulerScoreLaw.delta := by norm_num [EulerScoreLaw.delta]
  have δ := div_le_div_of_nonneg_left e0 (by positivity : (0:ℝ)<anchor*0.6931471803)
    (mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (by positivity : (0:ℝ) ≤ anchor))
  calc
    _ ≤ lowerRate b anchor mode k l*L := mul_le_mul_of_nonneg_left Llo lower0
    _ ≤ _ := mul_le_mul_of_nonneg_right (sub_le_sub_left δ _) lp.le

/-- A band mass involves only the frozen logarithmic rates and the
height floor, so it is quoted once for all larger heights. -/
theorem frozen_mass {n : ℕ} {b anchor : ℝ} (theta : Theta4) (bg : b < 0.55) (start : 980 ≤ anchor) (height : anchor ≤ height2 n)
    (mode : Bool) (k l : ℕ) (legal : 4 ≤ lowerRate b anchor mode k l*logAnchor anchor) :
    NarrowBandEnergy.harmonic (band b anchor n mode k l) ≤
      log (upperRate b anchor mode k l/lowerRate b anchor mode k l) +
        ExplicitPrimeEstimates.reciprocalRadius (lowerRate b anchor mode k l*logAnchor anchor)+
        exp (-(lowerRate b anchor mode k l*logAnchor anchor)) := by
  let L := logReference n
  have ap : 0 < anchor := (by norm_num : (0 : ℝ) < 980).trans_le start
  have lp : 0 < L := zero_lt_one.trans_le (log_one start height)
  have lowerp : 0 < lowerRate b anchor mode k l :=
    pos_of_mul_pos_left ((by norm_num : (0:ℝ)<4).trans_le legal) (by unfold logAnchor; positivity)
  have w0 : 0 ≤ frozenWidth anchor k l :=
    (by norm_num [JointPivotPhysical1077.roundingSlope] : 0 ≤ JointPivotPhysical1077.roundingSlope).trans (le_max_left _ _)
  have d0 : 0 ≤ degree mode := by cases mode <;> norm_num [degree]
  have bw : logLowerAt b anchor n mode k l ≤ logUpper b anchor n mode k l := by
    unfold logLowerAt logUpper
    have e0 : 0 ≤ EulerScoreLaw.delta := by norm_num [EulerScoreLaw.delta]
    have off0 : 0 ≤ EulerScoreLaw.delta/(anchor*log (2:ℝ)) := by positivity
    exact mul_le_mul_of_nonneg_right (by linarith only [w0,mul_nonneg d0 w0,off0]) lp.le
  have lowBand := lower_log_le (b:=b) start height mode k l lowerp.le
  have ellPos : 0 < logLowerAt b anchor n mode k l := (by norm_num : (0:ℝ)<4).trans_le (legal.trans lowBand)
  have b₀ : lowerRate b anchor mode k l*L ≤ logLowerAt b anchor n mode k l := by
    have e0 : 0 ≤ EulerScoreLaw.delta := by norm_num [EulerScoreLaw.delta]
    have δ := div_le_div_of_nonneg_left e0 (by positivity : (0:ℝ)<anchor*0.6931471803)
      (mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (by positivity : (0:ℝ) ≤ anchor))
    exact mul_le_mul_of_nonneg_right (sub_le_sub_left δ _) lp.le
  have ratio : logUpper b anchor n mode k l/logLowerAt b anchor n mode k l ≤ upperRate b anchor mode k l/lowerRate b anchor mode k l := by
    calc
      _ ≤ logUpper b anchor n mode k l/(lowerRate b anchor mode k l*L) :=
        div_le_div_of_nonneg_left (by exact (mul_pos (upperRate_pos bg mode k l) lp).le)
          (mul_pos lowerp lp) b₀
      _ = _ := by change (upperRate b anchor mode k l*L)/(lowerRate b anchor mode k l*L) = _; rw [mul_div_mul_right _ _ lp.ne']
  exact OccupiedNarrowBandEnergy.band_harmonic_frozen theta legal lowBand bw ratio

def rawMass (b anchor : ℝ) (mode : Bool) (k l : ℕ) : ℝ :=
  log (upperRate b anchor mode k l/lowerRate b anchor mode k l) +
    ExplicitPrimeEstimates.reciprocalRadius (lowerRate b anchor mode k l*logAnchor anchor)+
    exp (-(lowerRate b anchor mode k l*logAnchor anchor))

def ordinaryMoment (b anchor : ℝ) (mode : Bool) (k l : ℕ) (mass : ℝ) : ℝ :=
  let r := ordinaryRank b anchor mode k l
  exp mass*min mass (factor (lowerRate b anchor mode k l*logAnchor anchor)/(lowerRate b anchor mode k l*logAnchor anchor))*mass^(r-1)/(r.factorial:ℝ)

def markRate (b anchor : ℝ) (mode : Bool) (k l : ℕ) : ℝ :=
  max (31/250:ℝ) (floorRate b anchor mode k l-firstMarkedRank mode*upperRate b anchor mode k l)

def markCost (anchor rate : ℝ) : ℝ := 2.004*(1-(263/125:ℝ)*rate)^2/(rate*logAnchor anchor)

def markedMoment (b anchor : ℝ) (mode : Bool) (k l : ℕ) (mass : ℝ) : ℝ :=
  let r := firstMarkedRank mode
  markCost anchor (markRate b anchor mode k l)*(mass^r/(r.factorial:ℝ)) +
    markCost anchor (31/250)*(mass^(r+2)/((r+2).factorial:ℝ)*exp mass)

/-- The actual column energy now depends only on the fixed two-loss
coordinates and one upper quote for the common ordinary prime mass. -/
theorem frozen_energies {n s : ℕ} {b anchor : ℝ} {terminal : ℕ → ℤ} {x : Cell} {mass : ℝ}
    (theta : Theta4) (bg : b < 0.55) (start : 980 ≤ anchor) (height : anchor ≤ height2 n) (large : 3 ≤ cutoff n)
    (choices : admissibleTerminal n terminal) (chart : Chart n)
    (retained : PivotRectangleSupport.RetainsTests n s b terminal x (nonemptyCuts (chart x s)))
    (mode : Bool) :
    let k := shortSlot b n x mode
    let l := areaSlot n x
    4 ≤ lowerRate b anchor mode k l*logAnchor anchor → rawMass b anchor mode k l ≤ mass →
    4*((2^x.1:ℕ):ℝ)*guardedEnergy n b (passingCols n s b terminal x chart (false,mode)) ≤
        4*0.896^2*ordinaryMoment b anchor mode k l mass ∧
    4*((2^x.1:ℕ):ℝ)*guardedEnergy n b (passingCols n s b terminal x chart (true,mode)) ≤
        markedMoment b anchor mode k l mass := by
  intro k l legal massBound
  let L := logReference n
  have ap : 0 < anchor := (by norm_num : (0 : ℝ) < 980).trans_le start
  let ell := logLowerAt b anchor n mode k l
  let lower := lowerRate b anchor mode k l*logAnchor anchor
  let r := ordinaryRank b anchor mode k l
  let j := firstMarkedRank mode
  let C₁ := logMarkFloor b anchor n mode k l
  let C₂ := (31/250:ℝ)*L
  let rate := markRate b anchor mode k l
  have rp : 0 < r := ordinary_rank_pos b anchor mode k l
  have rEq : r-1+1=r := by omega
  have Llo : logAnchor anchor ≤ L := height_floor ((by norm_num : (0:ℝ) ≤ 980).trans start) height
  have Lp : 0 < L := (by unfold logAnchor; positivity : 0 < logAnchor anchor).trans_le Llo
  have lowerp : 0 < lower := (by norm_num : (0:ℝ)<4).trans_le legal
  have lowerRatep : 0 < lowerRate b anchor mode k l := pos_of_mul_pos_left lowerp (by unfold logAnchor; positivity)
  have ellBound : lower ≤ ell := lower_log_le (b:=b) start height mode k l lowerRatep.le
  have massCap := (frozen_mass theta bg start height mode k l legal).trans massBound
  have mass0 : 0 ≤ mass := (by unfold NarrowBandEnergy.harmonic; positivity
    : 0 ≤ NarrowBandEnergy.harmonic (band b anchor n mode k l)).trans massCap
  constructor
  · have raw := ordinary_energy theta start height large choices chart retained mode (r-1) (legal.trans ellBound) massCap
      (fun c hc => by rw [rEq]; exact ordinary_rank_le bg start height large choices chart retained mode hc)
    rw [rEq] at raw
    refine raw.trans ?_
    have q : factor ell/ell ≤ factor lower/lower := PrimeReciprocalSquareVariable.scaled_antitone
      (by linarith only [legal]) ellBound
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 4*0.896^2)
    change exp mass*min mass (factor ell/ell)*mass^(r-1)/(r.factorial:ℝ) ≤
      exp mass*min mass (factor lower/lower)*mass^(r-1)/(r.factorial:ℝ)
    gcongr
  · have raw := marked_energy theta start height large choices chart retained mode massCap
    have Eq₁ : C₁ = rate*L := by
      unfold C₁ logMarkFloor rate markRate longFloor logUpper L floorRate upperRate
      rw [max_mul_of_nonneg _ _ Lp.le]
      congr 1
      ring
    have Eq₂ : C₂ = (31/250:ℝ)*L := rfl
    have pay {C ρ : ℝ} (cp : 0 < ρ) (same : C=ρ*L) :
        2.004*(taper n C)^2/C ≤ markCost anchor ρ := by
      have tap : taper n C=1-(263/125:ℝ)*ρ := by
        unfold taper
        rw [same,←mul_assoc,mul_div_cancel_right₀ _ Lp.ne']
      rw [tap,same]
      unfold markCost
      exact div_le_div_of_nonneg_left (by positivity) (mul_pos cp (by unfold logAnchor; positivity))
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

#print axioms frozen_energies
#print axioms ordinary_rank_le
#print axioms frozen_mass
#print axioms marked_energy
#print axioms ordinary_energy
#print axioms column_data

end
end OppermannP2.JointPivotHarmonicColumn
