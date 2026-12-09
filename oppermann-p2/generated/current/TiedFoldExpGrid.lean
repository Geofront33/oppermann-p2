import TiedFoldExpGridData
import TiedFoldSupport
import OppermannP2.Analytic.ScoreSieveDirectedTranscendentals

/-! A single directed integer recurrence bounds all the exponential charge
edges used to rule out finite tied-prime candidates. -/

namespace OppermannP2.ScoreSieveCoprime.ExpGrid

open Real EulerScoreLaw
open ScoreGroupedFourierArithmetic (roundUp)
open ScoreGroupedFourierEnvelope (roundUp_le_cast)
open ScoreSieveDirectedTranscendentals (expSeries expError exp_series_bounds expUpper expUpper_sound expLower_sound)

private theorem scalePositive : (0:ℝ) < gridScale := by norm_num [gridScale]

def Brackets (k : ℕ) (pair : ℕ×ℕ) : Prop :=
  (pair.1:ℝ) ≤ gridScale*exp ((k:ℝ)/2000) ∧ gridScale*exp ((k:ℝ)/2000) ≤ pair.2

theorem stepFactor_sound :
    (stepFactor.1:ℝ)/gridScale ≤ exp (1/2000) ∧ exp (1/2000) ≤ (stepFactor.2:ℝ)/gridScale := by
  have series := exp_series_bounds (x:=1/2000) (n:=6) (by norm_num) (by decide)
  have rateLo : (stepFactor.1:ℚ)/gridScale ≤ expSeries (1/2000) 6-expError (1/2000) 6 := by decide +kernel
  have rateHi : expSeries (1/2000) 6+expError (1/2000) 6 ≤ (stepFactor.2:ℚ)/gridScale := by decide +kernel
  rw [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] at series
  constructor
  · refine le_trans ?_ series.1
    simpa only [Rat.cast_div,Rat.cast_natCast] using (Rat.cast_le.mpr rateLo : (_:ℝ) ≤ _)
  · refine series.2.trans ?_
    simpa only [Rat.cast_div,Rat.cast_natCast] using (Rat.cast_le.mpr rateHi : (_:ℝ) ≤ _)

theorem startEdge_sound : Brackets startIndex startEdge := by
  let precision := (100000000000000000000:ℕ)
  have high := expUpper_sound (8:ℚ) 4 24 precision (by decide) (by decide) (by norm_num)
  have low := expLower_sound (8:ℚ) 4 24 precision (by decide) (by decide) (by norm_num)
  have cap : (expUpper (8:ℚ) 4 24 precision:ℚ)/(precision:ℚ) ≤ (startEdge.2:ℚ)/gridScale := by decide +kernel
  have floor : (startEdge.1:ℚ)/gridScale ≤ ((expUpper (-8:ℚ) 4 24 precision:ℚ)/(precision:ℚ))⁻¹ := by decide +kernel
  have high' : exp 8 ≤ (startEdge.2:ℝ)/gridScale := by
    have first : exp 8 ≤ (expUpper (8:ℚ) 4 24 precision:ℝ)/(precision:ℝ) := by
      simpa only [Rat.cast_ofNat] using high
    refine first.trans ?_
    simpa only [Rat.cast_div,Rat.cast_natCast] using (Rat.cast_le.mpr cap : (_:ℝ) ≤ _)
  have low' : (startEdge.1:ℝ)/gridScale ≤ exp 8 := by
    have last : ((expUpper (-8:ℚ) 4 24 precision:ℝ)/(precision:ℝ))⁻¹ ≤ exp 8 := by
      simpa only [Rat.cast_ofNat] using low
    refine le_trans ?_ last
    simpa only [Rat.cast_inv,Rat.cast_div,Rat.cast_natCast] using
      (Rat.cast_le.mpr floor : (_:ℝ) ≤ _)
  unfold Brackets
  rw [show (startIndex:ℝ)/2000=8 by norm_num [startIndex]]
  exact ⟨by simpa only [mul_comm] using (div_le_iff₀ scalePositive).mp low',
    by simpa only [mul_comm] using (le_div_iff₀ scalePositive).mp high'⟩

theorem advance_sound {k : ℕ} {x : ℕ×ℕ} (h : Brackets k x) : Brackets (k+1) (advance x) := by
  have logNext : ((k+1:ℕ):ℝ)/2000 = (k:ℝ)/2000+(1/2000) := by push_cast; ring
  unfold Brackets advance
  rw [logNext,exp_add,←mul_assoc]
  have floor : (((x.1*stepFactor.1/gridScale:ℕ):ℝ)*gridScale) ≤ (x.1:ℝ)*stepFactor.1 := by
    exact_mod_cast Nat.div_mul_le_self (x.1*stepFactor.1) gridScale
  have ceil : ((x.2:ℝ)*stepFactor.2)/gridScale ≤ (roundUp (x.2*stepFactor.2) gridScale:ℝ) := by
    exact_mod_cast roundUp_le_cast (x.2*stepFactor.2) gridScale (by decide : 0<gridScale)
  refine ⟨(le_div_iff₀ scalePositive).mpr floor |>.trans ?_, le_trans ?_ ceil⟩
  · calc
      (x.1:ℝ)*stepFactor.1/gridScale = (x.1:ℝ)*((stepFactor.1:ℝ)/gridScale) := by ring
      _ ≤ _ := mul_le_mul h.1 stepFactor_sound.1 (by positivity) (by positivity)
  · calc
      _ ≤ (x.2:ℝ)*((stepFactor.2:ℝ)/gridScale) := mul_le_mul h.2 stepFactor_sound.2 (by positivity) (by positivity)
      _ = _ := by ring

theorem edge_sound (i : ℕ) : Brackets (startIndex+i) (edge i) := by
  induction i with
  | zero => exact startEdge_sound
  | succ i ih => exact advance_sound ih

/-- One integer edge strictly between the two ceiling bins certifies
that these two primes cannot have the same Euler charge. -/
theorem separates_charge {p q i : ℕ} (hp : 0 < p) (hq : 0 < q)
    (left : gridScale*p ≤ (edge i).1) (right : (edge i).2 < gridScale*q) : charge p < charge q := by
  obtain ⟨lo,hi⟩ := edge_sound i
  have p0 : 0 < (p:ℝ) := by exact_mod_cast hp
  have q0 : 0 < (q:ℝ) := by exact_mod_cast hq
  have p' : (p:ℝ) ≤ exp (((startIndex+i:ℕ):ℝ)/2000) := by
    apply le_of_mul_le_mul_left _ scalePositive
    exact (show (gridScale:ℝ)*p ≤ (edge i).1 by exact_mod_cast left).trans lo
  have q' : exp (((startIndex+i:ℕ):ℝ)/2000) < (q:ℝ) := by
    apply lt_of_mul_lt_mul_left _ scalePositive.le
    exact hi.trans_lt (by exact_mod_cast right)
  have leftLog := (Real.log_le_iff_le_exp p0).mpr p'
  have rightLog := (Real.lt_log_iff_exp_lt q0).mpr q'
  have leftScore : prefixScore p ≤ startIndex+i := Nat.ceil_le.mpr (by unfold delta; linarith)
  have rightScore : startIndex+i < prefixScore q := Nat.lt_ceil.mpr (by unfold delta; linarith)
  unfold charge
  exact_mod_cast leftScore.trans_lt rightScore

def Cleared (p q : ℕ) : Prop := 2000*(q-p) ≥ q ∨
  ∃ i, gridScale*p ≤ (edge i).1 ∧ (edge i).2 < gridScale*q

theorem different_charge_of_cleared {p q : ℕ} (positive : 0 < p) (order : p<q)
    (clear : Cleared p q) : charge p ≠ charge q := by
  intro same
  rcases clear with gap | ⟨i,left,right⟩
  · exact (not_lt_of_ge gap) (tied_charge_gap positive order same)
  · exact (ne_of_lt (separates_charge positive (positive.trans order) left right)) same

private theorem charge_mono {p q : ℕ} (positive : 0 < p) (order : p ≤ q) : charge p ≤ charge q := by
  have logOrder := Real.log_le_log (by exact_mod_cast positive : 0<(p:ℝ)) (by exact_mod_cast order : (p:ℝ)≤q)
  have divided := div_le_div_of_nonneg_right logOrder (by norm_num : 0 ≤ delta)
  unfold charge prefixScore
  exact_mod_cast Nat.ceil_mono divided

/-- Any other prime in a ceiling bin forces the nearest surviving neighbor
on at least one side into the same bin. The prime-position certificates can
use a superset of the primes, for example the survivors of a fixed wheel. -/
theorem excludes_tiedPrime_of_neighbors {before p laterNeighbor : ℕ}
    (beforePos : 0 < before) (beforeLt : before < p) (afterLt : p < laterNeighbor)
    (preceding : ∀ q : ℕ, q.Prime → 4001 ≤ q → q < p → q ≤ before)
    (following : ∀ q : ℕ, q.Prime → 4001 ≤ q → p < q → 2000*(q-p)<q → laterNeighbor ≤ q)
    (leftClear : Cleared before p) (rightClear : Cleared p laterNeighbor) : ¬ TiedPrime p := by
  rintro ⟨pLarge,pPrime,q,_,qPrime,qOdd,different,same⟩
  have qLarge := tied_charge_large qPrime pPrime qOdd (by omega) different same
  have pPos := beforePos.trans beforeLt
  rcases lt_or_gt_of_ne different with earlier | later
  · have early := preceding q qPrime qLarge earlier
    have near := charge_mono qPrime.pos early
    have bound := charge_mono beforePos beforeLt.le
    rw [same] at near
    exact different_charge_of_cleared beforePos beforeLt leftClear (le_antisymm bound near)
  · have late := following q qPrime qLarge later (tied_charge_gap pPos later same.symm)
    have near := charge_mono (pPos.trans afterLt) late
    have bound := charge_mono pPos afterLt.le
    rw [same] at near
    exact different_charge_of_cleared pPos afterLt rightClear (le_antisymm bound near)

#print axioms stepFactor_sound
#print axioms startEdge_sound
#print axioms edge_sound
#print axioms separates_charge
#print axioms excludes_tiedPrime_of_neighbors

end OppermannP2.ScoreSieveCoprime.ExpGrid
