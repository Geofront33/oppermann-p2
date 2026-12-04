import OppermannP2.Analytic.ReciprocalVerifiedCore
import OppermannP2.HalfTerminalQuadraticBankFees
import OppermannP2.HalfTerminalQuadraticEvenTailDebit

/-! Directed reciprocal-prime errors for the middle fees of a terminal row. -/

namespace OppermannP2.HalfTerminalQuadratic

open Real Finset Chebyshev MeasureTheory LegendreP2 LegendreP2.Cutpoints LegendreP2.FiniteSieve
open LegendreP2.DusartReduction (D g E kernel difference)
open LegendreP2.Elementary (up)
open LegendreP2.FiniteTriangle (up_real)
open LegendreP2.MarkBuckets (bucket bucket_eq)
open LegendreP2.PrimeMass (bin_eq)
open SchoenfeldUpstream
open HalfJoint (localFee «width»)
open private logC sqrtC theta_C_lower kernel_le from OppermannP2.Analytic.SchoenfeldBJSTail
open private endpoint endpoint_upper from OppermannP2.Analytic.SchoenfeldGreavesNoPsi
open private edge_mono edge_loglog inc_bound abel_identity from OppermannP2.HalfTerminalQuadraticPrimeCost
open private fee_buckets score_members from OppermannP2.HalfTerminalQuadraticRowCost
open private complete_low complete_middle split_bucket disjoint_bucket from OppermannP2.HalfTerminalQuadraticBankFees

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

def centeredPrecision : ℕ := 10^12

def centeredUpperTicks (k : ℕ) : ℕ :=
  if k < 3584 then 50000000 else
    min 66000000 (21100000+up (4*69315*k*centeredPrecision) (100*100000*128*2^(k/256)))

private abbrev startEdge : ℝ := (2:ℝ)^25
private abbrev spliceEdge : ℝ := (2:ℝ)^28

noncomputable def centeredError (k : ℕ) : ℝ := D (edge (k:ℕ))-D startEdge

private theorem start_eq : edge (3200:ℕ) = startEdge := by
  norm_num [edge, show (3200:ℝ)/128=(25:ℕ) by norm_num, Real.rpow_natCast]

private theorem splice_eq : edge (3584:ℕ) = spliceEdge := by
  norm_num [edge, show (3584:ℝ)/128=(28:ℕ) by norm_num, Real.rpow_natCast]

theorem centered_error_initial : centeredError 3200=0 := by
  change D (edge ((3200:ℕ):ℝ))-D startEdge=0
  rw [start_eq,sub_self]

private theorem start_le_edge {k : ℕ} (early : 3200 ≤ k) : startEdge ≤ edge (k:ℕ) := by
  rw [←start_eq]
  exact edge_mono (by exact_mod_cast early)

theorem centered_error_lower {k : ℕ} (early : 3200 ≤ k) : -(1/12001:ℝ) ≤ centeredError k := by
  have pair := verified_compact_reciprocal_splices.2.2
  exact (abs_lt.mp (joint_centered_reciprocal pair.1 pair.2 (start_le_edge early))).1.le

private theorem from_splice_with_endpoint {b : ℝ} (high : spliceEdge ≤ b) :
    D b-D spliceEdge ≤ 0.0000111 + endpoint b := by
  have rh := TailPrimeInputsRH.rh
  have hp : 1 < spliceEdge := by norm_num
  have divisor : 0 < spliceEdge*log spliceEdge := by have := log_pos hp; positivity
  have left : -(g spliceEdge*E spliceEdge) ≤ 0.0000107 := by
    unfold g E
    rw [show -((spliceEdge*log spliceEdge)⁻¹*(theta spliceEdge-spliceEdge)) =
        (spliceEdge-theta spliceEdge)/(spliceEdge*log spliceEdge) by rw [div_eq_mul_inv]; ring]
    apply (div_le_iff₀ divisor).mpr
    have th := theta_C_lower
    have ll := logC.1
    norm_num [spliceEdge] at th ll ⊢
    linarith only [th,ll]
  have upper := endpoint_upper rh ((by norm_num : (33554432:ℝ) ≤ spliceEdge).trans high)
  have integral : (∫ t in spliceEdge..b,kernel t*E t) ≤ 0.0000004 := by
    apply (kernel_le rh (a:=spliceEdge) le_rfl high).trans
    rw [sqrtC]
    have pow := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 19.407) logC.1 2
    apply (div_le_iff₀ (by positivity : 0 < (16384:ℝ)*(log spliceEdge)^2)).mpr
    linarith only [pow,logC.2]
  rw [difference hp high]
  linarith only [left,upper,integral]

private theorem root_floor {k : ℕ} : (2:ℝ)^(k/256:ℕ) ≤ sqrt (edge (k:ℕ)) := by
  apply le_sqrt_of_sq_le
  rw [←pow_mul,←rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<128)]
  have rounded := Nat.div_mul_le_self k 256
  exact_mod_cast (show (k/256)*2*128≤k by omega)

private theorem endpoint_ticks {k : ℕ} (early : 3200 ≤ k) :
    endpoint (edge (k:ℕ)) ≤
      ((up (4*69315*k*centeredPrecision) (100*100000*128*2^(k/256)):ℕ):ℝ)/centeredPrecision := by
  have hp : 1 < edge (k:ℕ) := (by norm_num : (1:ℝ) < startEdge).trans_le (start_le_edge early)
  have ln : log (edge (k:ℕ)) ≤ (69315:ℝ)*k/(100000*128) := by
    rw [edge,Real.log_rpow (by norm_num)]
    linarith only [mul_le_mul_of_nonneg_left (by linarith only [Real.log_two_lt_d9] :
      Real.log 2 ≤ (69315:ℝ)/100000) (by positivity : (0:ℝ)≤k/128)]
  have root := root_floor (k:=k)
  have approximation : endpoint (edge (k:ℕ)) ≤ (0.04:ℝ)*((69315:ℝ)*k/(100000*128))/(2:ℝ)^(k/256:ℕ) := by
    unfold endpoint
    have logTerm : 0 ≤ (0.98:ℝ)/log (edge (k:ℕ)) := div_nonneg (by norm_num) (log_pos hp).le
    refine (div_le_div_of_nonneg_right (sub_le_self _ logTerm) (sqrt_nonneg _)).trans ?_
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left ln (by norm_num)) (by positivity) root
  have round := up_real (4*69315*k*centeredPrecision) (100*100000*128*2^(k/256)) (by positivity)
  apply approximation.trans ((le_div_iff₀ (by norm_num [centeredPrecision] : (0:ℝ)<centeredPrecision)).mpr _)
  convert round using 1
  push_cast
  ring

theorem centered_error_upper {k : ℕ} (early : 3200 ≤ k) :
    centeredError k ≤ (centeredUpperTicks k:ℝ)/centeredPrecision := by
  have established := verified_compact_reciprocal_splices
  by_cases compact : k < 3584
  · have cap : edge (k:ℕ) ≤ spliceEdge := by
      rw [←splice_eq]
      exact edge_mono (by exact_mod_cast compact.le)
    have upper := established.1 _ _ (by norm_num : (3268999:ℝ) ≤ startEdge) (start_le_edge early) cap
    norm_num [centeredError,centeredUpperTicks,compact,centeredPrecision]
    linarith only [upper]
  · have high : spliceEdge ≤ edge (k:ℕ) := by
      rw [←splice_eq]
      exact edge_mono (by exact_mod_cast (Nat.le_of_not_gt compact))
    have entry := established.2.1 _ (by norm_num : (3268999:ℝ) ≤ startEdge) (by norm_num : startEdge ≤ spliceEdge)
    change D spliceEdge-D startEdge ≤ 0.00001 at entry
    have uniform := bjs_reciprocal_from_compact_anchor TailPrimeInputsRH.rh high
    have strong := from_splice_with_endpoint high
    have e := endpoint_ticks early
    rw [centeredUpperTicks,ite_eq_right compact,Nat.cast_min,
      ←min_div_div_right (by norm_num [centeredPrecision])]
    refine le_min ?_ ?_
    · change D (edge (k:ℕ))-D startEdge ≤ (66000000:ℝ)/centeredPrecision
      norm_num [centeredPrecision]
      linarith only [entry,uniform]
    · change D (edge (k:ℕ))-D startEdge ≤ _
      calc
        _ ≤ 0.0000211 + endpoint (edge (k:ℕ)) := by linarith only [entry,strong]
        _ ≤ 0.0000211 + _ := add_le_add_right e _
        _ = _ := by rw [Nat.cast_add,add_div]; norm_num [centeredPrecision]

def centeredFee (k current next : ℕ) : ℕ :=
  up (current*incNumerator k) (incDenominator k) +
    up ((current-next)*centeredUpperTicks (k+1)) centeredPrecision +
    up (next-current) 12001

def centeredSuffix (K : ℕ) (f : ℕ → ℕ) : ℕ :=
  let w := fun i => if i<K then f (3200+i) else 0
  ∑ i∈range K,centeredFee (3200+i) (w i) (w (i+1))

private theorem directed_fee {k current next : ℕ} (early : 3200 ≤ k) :
    (current:ℝ)*log (1+1/k) + ((current:ℝ)-next)*centeredError (k+1) ≤ centeredFee k current next := by
  have pos : 0 < k := by omega
  have inc := mul_le_mul_of_nonneg_left (inc_bound pos) (Nat.cast_nonneg (α:=ℝ) current)
  have rounded := up_real (current*incNumerator k) (incDenominator k) (by unfold incDenominator; positivity)
  rw [Nat.cast_mul,mul_div_assoc] at rounded
  have rise := up_real ((current-next)*centeredUpperTicks (k+1)) centeredPrecision (by decide)
  rw [Nat.cast_mul,mul_div_assoc] at rise
  have fall := up_real (next-current) 12001 (by decide)
  rw [Nat.cast_ofNat,div_eq_mul_one_div] at fall
  have upper := mul_le_mul_of_nonneg_left (centered_error_upper (k:=k+1) (by omega))
    (Nat.cast_nonneg (α:=ℝ) (current-next))
  have lower := mul_le_mul_of_nonneg_left (neg_le.mp (centered_error_lower (k:=k+1) (by omega)))
    (Nat.cast_nonneg (α:=ℝ) (next-current))
  have split : ((current:ℝ)-next)*centeredError (k+1) =
      ((current-next:ℕ):ℝ)*centeredError (k+1)+((next-current:ℕ):ℝ)*(-centeredError (k+1)) := by
    rcases le_total current next with h|h
    · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,Nat.cast_sub h]
      ring
    · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,Nat.cast_sub h]
      ring
  unfold centeredFee
  rw [split,Nat.cast_add,Nat.cast_add]
  linarith only [inc.trans rounded,upper.trans rise,lower.trans fall]

/-- Grouped prime mass with a directed, checked price for each change of fee. -/
theorem centeredSuffix_with (K : ℕ) (f : ℕ → ℕ) (charge : ℕ → ℕ → ℕ → ℕ)
    (directed : ∀ {k current next : ℕ}, 3200 ≤ k →
      (current:ℝ)*log (1+1/k) + ((current:ℝ)-next)*centeredError (k+1) ≤ charge k current next) :
    let w := fun i => if i<K then f (3200+i) else 0
    (∑ i∈range K,(f (3200+i):ℝ)*(∑ p∈bucket (3200+i) (3200+i+1),(1:ℝ)/p)) ≤
      ((∑ i∈range K,charge (3200+i) (w i) (w (i+1)):ℕ):ℝ) := by
  let w₀ : ℕ → ℕ := fun i=>if i<K then f (3200+i) else 0
  let w : ℕ → ℝ := fun i=>w₀ i
  let drift : ℕ → ℝ := fun i=>centeredError (3200+i)
  have bin (i : ℕ) : (∑ p∈bucket (3200+i) (3200+i+1),(1:ℝ)/p) =
      drift (i+1)-drift i+log (1+1/(3200+i:ℕ)) := by
    rw [bucket_eq _ _ (by omega) (by omega),bin_eq (Nat.floor_mono (edge_mono (by push_cast; linarith)))]
    unfold drift centeredError D
    rw [edge_loglog (by omega),edge_loglog (by omega)]
    have kp : 0 < ((3200+i:ℕ):ℝ) := by positivity
    have ks : 0 < ((3200+(i+1):ℕ):ℝ) := by positivity
    have ratio : ((3200+(i+1):ℕ):ℝ)/(3200+i:ℕ)=1+1/(3200+i:ℕ) := by
      field_simp
      push_cast
      ring
    rw [←ratio,Real.log_div ks.ne' kp.ne']
    simp only [Nat.add_assoc]
    ring
  have grouped := abel_identity w drift K
  have last : w K=0 := by simp [w,w₀]
  have first : drift 0=0 := by simpa [drift] using centered_error_initial
  rw [last,first,zero_mul,mul_zero,add_zero,sub_zero] at grouped
  calc
    _ = (∑ i∈range K,w i*log (1+1/(3200+i:ℕ))) + ∑ i∈range K,w i*(drift (i+1)-drift i) := by
      rw [←sum_add_distrib]
      apply sum_congr rfl
      intro i hi
      rw [bin,mul_add,add_comm]
      simp [w,w₀,mem_range.mp hi]
    _ ≤ _ := by
      rw [grouped,←sum_add_distrib,Nat.cast_sum]
      apply sum_le_sum
      intro i _
      simpa only [w,drift,Nat.add_assoc] using
        directed (current:=w₀ i) (next:=w₀ (i+1)) (show 3200 ≤ 3200+i by omega)

theorem centeredSuffix_sound (K : ℕ) (f : ℕ → ℕ) :
    (∑ i∈range K,(f (3200+i):ℝ)*(∑ p∈bucket (3200+i) (3200+i+1),(1:ℝ)/p)) ≤ centeredSuffix K f :=
  centeredSuffix_with K f centeredFee directed_fee

def centeredMarkingWord (Y : ℕ) (f : ℕ → ℕ) : ℕ :=
  lowWord f+middleWord f+centeredSuffix (Y-3200) f

/-- Split a centered ledger without rounding the Abel difference at the split. -/
theorem centeredMarkingWord_split {Y cut : ℕ} (f : ℕ → ℕ)
    (leftFits : 3200≤cut) (rightFits : cut≤Y) (closed : f Y=0) :
    centeredMarkingWord Y f = lowWord f+middleWord f+
      (∑ j∈range (cut-3200),centeredFee (3200+j) (f (3200+j)) (f (3200+j+1)))+
      ∑ j∈range (Y-cut),centeredFee (cut+j) (f (cut+j)) (f (cut+j+1)) := by
  have suffix : centeredSuffix (Y-3200) f =
      ∑ j∈range (Y-3200),centeredFee (3200+j) (f (3200+j)) (f (3200+j+1)) := by
    unfold centeredSuffix
    apply sum_congr rfl
    intro j hj
    have live := mem_range.mp hj
    by_cases last : j+1=Y-3200
    · simp [live,last,Nat.add_assoc,Nat.add_sub_of_le (leftFits.trans rightFits),closed]
    · have next : j+1<Y-3200 := by omega
      simp [live,next,Nat.add_assoc]
  have length : Y-3200=(cut-3200)+(Y-cut) := by omega
  have translate (j : ℕ) : 3200+(cut-3200+j)=cut+j := by omega
  unfold centeredMarkingWord
  rw [suffix,length,sum_range_add]
  simp only [translate,Nat.add_assoc]

/-- The centered Abel calculation supplies the exact suffix used by the bank
readout once scores below 3200 have been charged by the verified prime bank. -/
theorem centered_bank_fee_total {Y : ℕ} (live : 3200≤Y) (f : ℕ → ℕ) :
    (∑ p ∈ (Nat.primesBelow ⌈edge Y⌉₊).filter (fun p=>5793≤p),(f (smallScore p):ℝ)/p) ≤
      centeredMarkingWord Y f :=
  bank_fee_total_of_suffix live f (centeredSuffix_sound (Y-3200) f)

def middleDebitWord (f : ℕ → ℕ) : ℕ :=
  lowWord (fun k=>if k<1602 then 0 else f k)+middleWord f+centeredSuffix 24359 f

theorem middle_fees_sound (K : ℕ) (f : ℕ → ℕ) :
    (∑ p∈bucket 1602 (3200+K),(f (smallScore p):ℝ)/p) ≤
      ((lowWord (fun k=>if k<1602 then 0 else f k)+middleWord f+centeredSuffix K f:ℕ):ℝ) := by
  let trim : ℕ → ℕ := fun k=>if k<1602 then 0 else f k
  have low := complete_low trim
  change (∑ p∈bucket 1600 2816,(trim (smallScore p):ℝ)/p) ≤ lowWord trim at low
  rw [split_bucket (a:=1600) (b:=1602) (c:=2816) (by decide) (by decide),
    sum_union (disjoint_bucket 1600 1602 2816)] at low
  have head : (∑ p∈bucket 1600 1602,(trim (smallScore p):ℝ)/p)=0 := by
    apply sum_eq_zero
    intro p hp
    simp [trim,(score_members.mp hp).2.2]
  rw [head,zero_add] at low
  have remove (p : ℕ) (hp : p∈bucket 1602 2816) : (trim (smallScore p):ℝ)/p=(f (smallScore p):ℝ)/p := by
    simp [trim,not_lt_of_ge (score_members.mp hp).2.1]
  rw [sum_congr rfl remove] at low
  have medium := complete_middle f
  change (∑ p∈bucket 2816 3200,(f (smallScore p):ℝ)/p) ≤ middleWord f at medium
  have high := centeredSuffix_sound K f
  rw [←fee_buckets] at high
  rw [split_bucket (a:=1602) (b:=3200) (c:=3200+K) (by decide) (by omega),
    sum_union (disjoint_bucket 1602 3200 (3200+K)),
    split_bucket (a:=1602) (b:=2816) (c:=3200) (by decide) (by decide),
    sum_union (disjoint_bucket 1602 2816 3200)]
  simpa only [Nat.cast_add,trim] using add_le_add (add_le_add low medium) high

theorem middleDebitWord_sound (f : ℕ → ℕ) :
    (∑ p∈bucket 1602 27559,(f (smallScore p):ℝ)/p) ≤ middleDebitWord f := by
  have checked := middle_fees_sound 24359 f
  rw [show (3200+24359:ℕ)=27559 by decide] at checked
  exact checked

/-- Numerical words need only upper-bound the actual middle prices. -/
theorem first_narrow_of_middle_prices {n : ℕ} (band : InFiniteScore 30812 30813 n) (f : ℕ → ℕ)
    (positive : middleDebitWord f ≤ 545733484325)
    (quotes : ∀ A, A=n^2 ∨ A=n*(n+1) → ∀ p∈bucket 1602 27559,
      (p:ℝ)*((Grid.Q:ℝ)/«width» n)*localFee n A p 5793 (61626:ℕ) (30341:ℕ)/(30341:ℕ) ≤
        f (smallScore p)) : HoldsAt n := by
  apply EvenSeed.first_narrow_of_middle_debit band
  intro A side
  have physical : (∑ p∈bucket 1602 27559,
      (Grid.Q:ℝ)/«width» n*localFee n A p 5793 (61626:ℕ) (30341:ℕ)/(30341:ℕ)) ≤
      ∑ p∈bucket 1602 27559,(f (smallScore p):ℝ)/p := by
    apply sum_le_sum
    intro p hp
    have prime := (score_members.mp hp).1
    apply (le_div_iff₀ (Nat.cast_pos.mpr prime.pos)).mpr
    convert quotes A side p hp using 1
    ring
  exact physical.trans ((middleDebitWord_sound f).trans (Nat.cast_le.mpr positive))

#print axioms centered_error_lower
#print axioms centered_error_upper
#print axioms centeredSuffix_sound
#print axioms centered_bank_fee_total
#print axioms centeredMarkingWord_split
#print axioms first_narrow_of_middle_prices

end OppermannP2.HalfTerminalQuadratic
