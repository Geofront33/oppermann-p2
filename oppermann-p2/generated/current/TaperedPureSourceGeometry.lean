import AdaptiveMarkedDepth
import PureMarkWindow1230

/-! Read the accepted ordinary word from the adjusted pure-mark packets
and carry its actual level into the two dyadic area constraints. -/

namespace OppermannP2.TaperedPureSourceGeometry

open Finset Real TentTailCount ScoreSievePhysicalAxes ScoreSieveShiftedAssembly
open ScoreSievePhysical (markedPrimes mem_markedPrimes)
open ScoreSieveLevels (base level_bounds)
open ScoreSieveMarked (grossHeight lastHeight spatialHeight)
open EulerScoreLaw (charge delta law charge_mono)
open ScoreSievePhysicalFootprint ScoreSieveScoreGeometry
open ScoreSievePhysicalSupport (prefix_budget)
open AdaptiveMarkedDepth (pureSource depthAt capAtSpatial)
open private full_axes from OppermannP2.Analytic.HeadTail.HeadTailHighMarkSupportAudit
open private log_prod_bounds from OppermannP2.Analytic.ScoreSievePhysicalFootprint
open scoped Classical

noncomputable section

theorem source_read {markCap : ℕ → ℕ} {n s : ℕ} {terminal : ℕ → ℤ} {a : MarkedAxes}
    (positive : 0 < logReference n)
    (hit : a∈pureSource n s (2/5) markCap terminal) :
    a.1 ∈ markedPrimes (logReference n) ∧ (2/5:ℝ)*logReference n < log (a.1:ℝ) ∧
      a.2.2 = ∅ ∧ a.2.1 ∈ acceptedModuli (reference n) terminal
        (markCap a.1-s) (markChecked a.1) := by
  obtain ⟨inside,high⟩ := mem_filter.mp hit
  obtain ⟨mark,passes,fibre⟩ := mem_supportAt.mp inside
  have unit : a.1 ≠ 1 := by
    intro eq
    rw [eq,Nat.cast_one,log_one] at high
    exact (not_lt_of_ge (mul_nonneg (by norm_num) positive.le)) high
  have selection : HeadTailSelection.selector (reference n) (2/5) a.1 (a.2.1 ∪ a.2.2) =
      a.2.1 ∪ a.2.2 := ite_eq_left high
  unfold rowCounts at fibre
  rw [selection,full_axes] at fibre
  have empty : a.2.2 = ∅ := congrArg Prod.snd fibre
  unfold moduliAt capAt at passes
  rw [ite_eq_right unit,empty,union_empty] at passes
  exact ⟨(mem_insert.mp mark).resolve_left unit,high,empty,passes⟩

theorem source_ordinary_log {spatial : ℝ} {n s : ℕ} {terminal : ℕ → ℤ} {a : MarkedAxes}
    (spatialLower : 0.498 ≤ spatial) (positive : 0 < logReference n)
    (choices : ∀ p∈ordinarySet (reference n), ∃ w>0,(terminal p,w)∈law p)
    (hit : a∈pureSource n s (2/5) (capAtSpatial spatial (logReference n)) terminal) :
    log ((product a.2.1:ℕ):ℝ) ≤ depthAt spatial (log (a.1:ℝ)/logReference n)*logReference n := by
  let L := logReference n
  let p := a.1
  let budget := capAtSpatial spatial L p-s
  obtain ⟨mark,_,_,passes⟩ := source_read positive hit
  have prime := (mem_markedPrimes.mp mark).1
  let xs := primeWord a.2.1
  have word : xs ∈ acceptedWords (reference n) terminal budget (markChecked p) := primeWord_mem passes
  have ordinary (q : ℕ) (hq : q∈xs) : q∈ordinarySet (reference n) :=
    List.mem_toFinset.mpr ((accepted_word_sublist word).subset hq)
  have lower (q : ℕ) (hq : q∈xs) : 3≤q := (mem_ordinarySet.mp (ordinary q hq)).2.1
  have ord := (accepted_word_descending word).imp (fun h => charge_mono h.le)
  have nonneg (q : ℕ) (_ : q∈xs) : 0≤charge q := Int.natCast_nonneg _
  have cubic (q : ℕ) (hq : q∈xs) : 3*charge q≤terminal q := by
    obtain ⟨w,hw,hmem⟩ := choices q (ordinary q hq)
    exact EulerScoreLaw.terminal_support (lower q hq) hmem hw
  have checked : markChecked p = true := by simp [markChecked,p,prime.ne_one]
  have first (q : ℕ) (qs : List ℕ) (_ : xs=q::qs) (unchecked : markChecked p = false) :
      2*charge q < (budget:ℤ) := by rw [checked] at unchecked; contradiction
  have chosen := envelope_scaledIntCharge (by norm_num [delta] : 0<delta)
    (prefix_budget ord nonneg cubic first (mem_filter.mp word).2)
  have total := scoreSum_le_budget (show 0 ≤ delta*(budget:ℝ) by positivity)
    (fun q hq => (log_nonneg (by exact_mod_cast (by decide : 1≤3).trans (lower q hq))).trans
      (charge_rounding (lower q hq)).1) chosen
  have dlog := (log_prod_bounds lower).1.trans total
  rw [show xs.prod=product a.2.1 from OccupiedSupport.word_product a.2.1] at dlog
  have top : log (p:ℝ)/L ≤ lastHeight :=
    (div_le_iff₀ positive).mpr (by
      have last := log_le_log (Nat.cast_pos.mpr prime.pos) (mem_markedPrimes.mp mark).2.2.le
      simpa only [log_exp] using last)
  have depthNonneg : 0 ≤ depthAt spatial (log (p:ℝ)/L) := by
    unfold depthAt
    apply le_min
    · norm_num [grossHeight,lastHeight] at top ⊢
      linarith only [top]
    · apply le_min <;> norm_num [spatialHeight,lastHeight] at top ⊢ <;> linarith only [top,spatialLower]
  have level := (level_bounds (mul_nonneg depthNonneg positive.le)).2
  calc
    _ ≤ delta*(budget:ℝ) := dlog
    _ ≤ delta*(capAtSpatial spatial L p:ℝ) := mul_le_mul_of_nonneg_left
      (by exact_mod_cast (Nat.sub_le (capAtSpatial spatial L p) s)) (by norm_num)
    _ ≤ _ := by rw [mul_comm]; exact level

theorem source_log_bounds {spatial : ℝ} {n s : ℕ} {terminal : ℕ → ℤ} {a : MarkedAxes}
    (spatialLower : 0.498 ≤ spatial) (positive : 0 < logReference n)
    (choices : ∀ p∈ordinarySet (reference n), ∃ w>0,(terminal p,w)∈law p)
    (hit : a∈pureSource n s (2/5) (capAtSpatial spatial (logReference n)) terminal) :
    let x := log (a.1:ℝ)
    let y := log ((product a.2.1:ℕ):ℝ)
    x+y ≤ grossHeight*logReference n ∧
    4*x+y ≤ (2*spatialHeight+2*lastHeight)*logReference n := by
  intro x y
  let L := logReference n
  change x+y ≤ grossHeight*L ∧ 4*x+y ≤ (2*spatialHeight+2*lastHeight)*L
  have logBound := source_ordinary_log spatialLower positive choices hit
  change y ≤ depthAt spatial (x/L)*L at logBound
  have gross : depthAt spatial (x/L) ≤ grossHeight-x/L := min_le_left _ _
  have taper : depthAt spatial (x/L) ≤ 2*spatialHeight-2*(x/L)+2*(lastHeight-x/L) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have ex : x/L*L = x := div_mul_cancel₀ _ positive.ne'
  have first := logBound.trans (mul_le_mul_of_nonneg_right gross positive.le)
  rw [sub_mul,ex] at first
  refine ⟨by linarith only [first],?_⟩
  have second := logBound.trans (mul_le_mul_of_nonneg_right taper positive.le)
  have shape : (2*spatialHeight-2*(x/L)+2*(lastHeight-x/L))*L =
      (2*spatialHeight+2*lastHeight)*L-4*x := by
    field_simp [show L ≠ 0 from positive.ne']
    ring
  rw [shape] at second
  linarith only [second]

theorem source_dyadic_bounds {spatial : ℝ} {n s : ℕ} {terminal : ℕ → ℤ} {a : MarkedAxes} {h : ℝ}
    (spatialLower : 0.498 ≤ spatial) (positive : 0 < logReference n) (scale : logReference n=h*log 2)
    (choices : ∀ p∈ordinarySet (reference n), ∃ w>0,(terminal p,w)∈law p)
    (hit : a∈pureSource n s (2/5) (capAtSpatial spatial (logReference n)) terminal) :
    let i : ℝ := (a.1.log2:ℕ)
    let j : ℝ := ((product a.2.1).log2:ℕ)
    i+j ≤ grossHeight*h ∧ 4*i+j ≤ (2*spatialHeight+2*lastHeight)*h ∧
      (2/5:ℝ)*h-1 ≤ i ∧ i ≤ lastHeight*h := by
  intro i j
  obtain ⟨tag,high,_,passes⟩ := source_read positive hit
  obtain ⟨prime,_,top⟩ := mem_markedPrimes.mp tag
  have last := log_le_log (Nat.cast_pos.mpr prime.pos) top.le
  rw [log_exp,scale] at last
  have logTwo : 0 < log (2:ℝ) := log_pos (by norm_num)
  have low {m : ℕ} (m0 : m ≠ 0) : (m.log2:ℝ)*log 2 ≤ log (m:ℝ) := by
    have box := (Nat.log2_eq_iff m0).mp (rfl : m.log2=m.log2)
    rw [←log_pow]
    exact log_le_log (by positivity) (by exact_mod_cast box.1)
  have iLow := low prime.ne_zero
  have ordinary := acceptedModuli_subset passes
  have productPositive : 0 < product a.2.1 :=
    product_pos (fun q hq => ordinarySet_primes (reference n) q (ordinary hq))
  have jLow := low productPositive.ne'
  have highI : log (a.1:ℝ) < (i+1)*log 2 := by
    have box := (Nat.log2_eq_iff prime.ne_zero).mp (rfl : a.1.log2=a.1.log2)
    rw [show i+1=((a.1.log2+1:ℕ):ℝ) by dsimp [i]; push_cast; rfl, ←log_pow]
    exact log_lt_log (Nat.cast_pos.mpr prime.pos) (by exact_mod_cast box.2)
  obtain ⟨area,taper⟩ := source_log_bounds spatialLower positive choices hit
  rw [scale] at area taper high
  change i*log 2 ≤ log (a.1:ℝ) at iLow
  change j*log 2 ≤ log ((product a.2.1:ℕ):ℝ) at jLow
  refine ⟨(le_of_mul_le_mul_right ?_ logTwo),(le_of_mul_le_mul_right ?_ logTwo),
    (le_of_mul_le_mul_right ?_ logTwo),(le_of_mul_le_mul_right ?_ logTwo)⟩
  · rw [add_mul,mul_assoc]
    exact (add_le_add iLow jLow).trans area
  · rw [add_mul,mul_assoc,mul_assoc]
    exact (add_le_add (mul_le_mul_of_nonneg_left iLow (by norm_num)) jLow).trans taper
  · linarith only [high,highI]
  · rw [mul_assoc]
    exact iLow.trans last

#print axioms source_read
#print axioms source_ordinary_log
#print axioms source_log_bounds
#print axioms source_dyadic_bounds

end
end OppermannP2.TaperedPureSourceGeometry
