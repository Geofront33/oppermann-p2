import OppermannP2.HalfTerminalQuadraticCenteredCost
import OppermannP2.HalfTerminalQuadraticEvenTailExtension

/-! A directed endpoint comparison improves the centered reciprocal error. -/

namespace OppermannP2.HalfTerminalQuadratic

open Real Finset Chebyshev MeasureTheory LegendreP2 LegendreP2.Cutpoints LegendreP2.FiniteSieve
open LegendreP2.DusartReduction (D g E kernel difference)
open LegendreP2.Elementary (up)
open LegendreP2.FiniteTriangle (up_real)
open LegendreP2.MarkBuckets (bucket bucket_eq)
open LegendreP2.PrimeMass (bin_eq)
open SchoenfeldUpstream
open ButheTransfer.ReciprocalBins
open ExplicitChebyshevButhe (logDen)
open HalfJoint (localFee «width»)
open private logC sqrtC kernel_le from OppermannP2.Analytic.SchoenfeldBJSTail
open private endpoint endpoint_upper from OppermannP2.Analytic.SchoenfeldGreavesNoPsi
open private splice_eq endpoint_ticks from OppermannP2.HalfTerminalQuadraticCenteredCost
open private edge_mono edge_loglog inc_bound abel_identity from OppermannP2.HalfTerminalQuadraticPrimeCost
open private fee_buckets score_members from OppermannP2.HalfTerminalQuadraticRowCost
open private complete_low complete_middle split_bucket disjoint_bucket from OppermannP2.HalfTerminalQuadraticBankFees

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 50000

private abbrev A : ℝ := (2:ℝ)^25
private abbrev C : ℝ := (2:ℝ)^28

theorem centered_anchor_drop : D C - D A ≤ -0.000009 := by
  let x := jointBase25
  let y := reciprocal0233_9
  have firstNat : x.point=2^25 := jointBase25_point
  have lastNat : y.point=2^28 := by decide +kernel
  have first : (x.point:ℝ)=A := by rw [firstNat]; norm_num
  have last : (y.point:ℝ)=C := by rw [lastNat]; norm_num
  have ⟨xl,_⟩ := Carry.fixedEndpointWords jointBase25_valid (by decide +kernel)
  have ⟨_,yu⟩ := Carry.fixedEndpointWords reciprocal0233_9_valid (by decide +kernel)
  have accepted : y.hi-(logLogWords y.point).1-(x.lo-(logLogWords x.point).2) ≤
      -(368640000:ℤ) := by decide +kernel
  have xOne : 1 < (x.point:ℝ) := by rw [first]; norm_num
  have yOne : 1 < (y.point:ℝ) := by rw [last]; norm_num
  have relation := sub_le_sub yu xl
  have scaled : (logDen:ℝ)*(D C-D A) ≤ -(368640000:ℝ) := by
    rw [←first,←last,←shifted_difference 3268999 xOne yOne,mul_sub]
    exact relation.trans (by exact_mod_cast accepted)
  norm_num [logDen] at scaled
  linarith only [scaled]

private theorem theta_anchor_lower : (268396820:ℝ) ≤ theta C := by
  let n : ℕ := 268435456
  let m : ℕ := 268437139
  have endpointValue : (268413660:ℝ) ≤ theta (m:ℝ) := by
    apply le_trans ?_ (show _ ≤ theta (m:ℝ) from CompactThetaCount.compact0141_3_valid.1.1)
    norm_num [CompactThetaCount.compact0141_3,ExplicitChebyshevButhe.logDen]
  have logm : log (m:ℝ) ≤ 20 := by
    apply (log_le_log (by norm_num [m] : (0:ℝ) < m)
      (by norm_num [m] : (m:ℝ) ≤ (2:ℝ)^28*(257/256))).trans
    rw [log_mul (by positivity) (by norm_num),log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [log_two_lt_d9,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<257/256)]
  have compared : CompactThetaCount.blockPrimes n m ⊆ (Ioc n m).filter Odd := by
    intro p hp
    obtain ⟨interval,prime⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨interval,prime.odd_of_ne_two (by
      have lo := (mem_Ioc.mp interval).1
      unfold n at lo
      omega)⟩
  have maxCount : ((Ioc n m).filter Odd).card ≤ 842 := by decide +kernel
  have count := (card_le_card compared).trans maxCount
  have diff : theta (m:ℝ)-theta (n:ℝ) ≤ 16840 := calc
    _ = _ := CompactThetaCount.theta_increase (by decide : n ≤ m)
    _ ≤ ∑ p ∈ CompactThetaCount.blockPrimes n m,(20:ℝ) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨interval,prime⟩ := mem_filter.mp hp
      exact (log_le_log (Nat.cast_pos.mpr prime.pos)
        (Nat.cast_le.mpr (mem_Ioc.mp interval).2)).trans logm
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      have cardBound : ((CompactThetaCount.blockPrimes n m).card:ℝ) ≤ 842 := by exact_mod_cast count
      linarith only [cardBound]
  rw [show C=(n:ℝ) by norm_num [C,n]]
  linarith only [diff,endpointValue]

private theorem centered_after_anchor_with_slack {b : ℝ} (high : C ≤ b) :
    D b-D A ≤ endpoint b-0.0000011 := by
  have cp : 1 < C := by norm_num
  have divisor : 0 < C*log C := by have := log_pos cp; positivity
  have left : -(g C*E C) ≤ 0.0000075 := by
    unfold g E
    rw [show -((C*log C)⁻¹*(theta C-C)) = (C-theta C)/(C*log C) by rw [div_eq_mul_inv]; ring]
    apply (div_le_iff₀ divisor).mpr
    have th := theta_anchor_lower
    have ll := logC.1
    norm_num [C] at th ll ⊢
    linarith only [th,ll]
  have upper := endpoint_upper TailPrimeInputsRH.rh ((by norm_num : (33554432:ℝ) ≤ C).trans high)
  have integral : (∫ t in C..b,kernel t*E t) ≤ 0.0000004 := by
    apply (kernel_le TailPrimeInputsRH.rh (a:=C) le_rfl high).trans
    rw [sqrtC]
    have pow := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 19.407) logC.1 2
    apply (div_le_iff₀ (by positivity : 0 < (16384:ℝ)*(log C)^2)).mpr
    linarith only [pow,logC.2]
  have fromAnchor : D b-D C ≤ 0.0000079+endpoint b := by
    rw [difference cp high]
    linarith only [left,upper,integral]
  calc
    D b-D A = (D b-D C)+(D C-D A) := by ring
    _ ≤ 0.0000079+endpoint b+(-0.000009) := add_le_add fromAnchor centered_anchor_drop
    _ ≤ endpoint b-0.0000011 := by linarith

private theorem centered_after_anchor {b : ℝ} (high : C ≤ b) : D b-D A ≤ endpoint b :=
  (centered_after_anchor_with_slack high).trans (by linarith)

def sharperUpperTicks (k : ℕ) : ℕ :=
  if k < 3584 then centeredUpperTicks k else
    min (centeredUpperTicks k)
      (up (4*69315*k*centeredPrecision) (100*100000*128*2^(k/256)))

theorem centered_error_sharper_upper {k : ℕ} (early : 3200 ≤ k) :
    centeredError k ≤ (sharperUpperTicks k:ℝ)/centeredPrecision := by
  by_cases compact : k < 3584
  · simpa only [sharperUpperTicks,ite_eq_left compact] using centered_error_upper early
  have high : C ≤ edge (k:ℕ) := by
    have location : edge (3584:ℕ)=C := splice_eq
    rw [←location]
    exact edge_mono (by exact_mod_cast Nat.le_of_not_gt compact)
  rw [sharperUpperTicks,ite_eq_right compact,Nat.cast_min,
    ←min_div_div_right (by norm_num [centeredPrecision])]
  exact le_min (centered_error_upper early) ((centered_after_anchor high).trans (endpoint_ticks early))

private theorem scaled_endpoint_small {k : ℕ} (large : 4096 ≤ k) :
    up (4*69315*k*centeredPrecision) (100*100000*128*2^(k/256)) ≤ 44900000 := by
  have atLeast : 16 ≤ k/256 := by omega
  let j := k/256-16
  have exponent : k/256=16+j := by omega
  have growth (i : ℕ) : 17+i ≤ 17*2^i := by
    induction i with
    | zero => decide
    | succ i ih =>
      rw [pow_succ,←Nat.mul_assoc]
      have pos : 17 ≤ 17*2^i := Nat.le_mul_of_pos_right _ (by positivity)
      omega
  have step : k ≤ 256*(17+j) := by omega
  have first := step.trans (Nat.mul_le_mul_left 256 (growth j))
  apply (ceilDiv_le_iff_le_mul (by positivity)).mpr
  calc
    _ ≤ (4*69315*(256*17)*centeredPrecision)*2^j := by
      simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using
        Nat.mul_le_mul_right centeredPrecision (Nat.mul_le_mul_left (4*69315) first)
    _ ≤ _ := by
      rw [exponent,pow_add]
      simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using
        Nat.mul_le_mul_right (2^j)
          (by decide : 4*69315*(256*17)*centeredPrecision ≤ (100*100000*128*2^16)*44900000)

noncomputable def centeredRebate : ℝ := 211/10000000

private noncomputable def centerStep (rebate : ℝ) (k : ℕ) : ℝ :=
  if 4096 ≤ k then rebate else 0

private noncomputable def shiftedError (rebate : ℝ) (k : ℕ) : ℝ :=
  centeredError k+centerStep rebate k

private theorem shifted_upper {rebate : ℝ} {k : ℕ} (size : rebate ≤ 222/10000000)
    (early : 3200 ≤ k) :
    shiftedError rebate k ≤ (centeredUpperTicks k:ℝ)/centeredPrecision := by
  by_cases large : 4096 ≤ k
  · have strong : C ≤ edge (k:ℕ) := by
      have location : edge (3584:ℕ)=C := splice_eq
      rw [←location]
      exact edge_mono (by exact_mod_cast (show 3584 ≤ k by omega))
    have small := scaled_endpoint_small large
    have endpointBound := endpoint_ticks early
    have anchored := centered_after_anchor_with_slack strong
    have before : ¬k<3584 := by omega
    have cap : 21100000+up (4*69315*k*centeredPrecision) (100*100000*128*2^(k/256)) ≤
        66000000 := by omega
    rw [shiftedError,centerStep,ite_eq_left large,centeredUpperTicks,ite_eq_right before,min_eq_right cap,
      Nat.cast_add,add_div]
    have rebateRatio : ((21100000:ℕ):ℝ)/centeredPrecision=(0.0000211:ℝ) := by
      norm_num [centeredPrecision]
    rw [rebateRatio]
    change centeredError k ≤ _ at anchored
    linarith only [anchored,endpointBound,size]
  · simpa only [shiftedError,centerStep,ite_eq_right large,add_zero] using centered_error_upper early

private theorem shifted_lower {rebate : ℝ} {k : ℕ} (nonnegative : 0 ≤ rebate)
    (early : 3200 ≤ k) : -(1/12001:ℝ) ≤ shiftedError rebate k := by
  have shift : 0 ≤ centerStep rebate k := by
    unfold centerStep
    split
    · exact nonnegative
    · exact le_rfl
  exact (centered_error_lower early).trans (le_add_of_nonneg_right shift)

private theorem shifted_fee {rebate : ℝ} {k current next : ℕ} (nonnegative : 0 ≤ rebate)
    (size : rebate ≤ 222/10000000) (early : 3200 ≤ k) :
    (current:ℝ)*log (1+1/k) + ((current:ℝ)-next)*shiftedError rebate (k+1) ≤ centeredFee k current next := by
  have pos : 0 < k := by omega
  have inc := mul_le_mul_of_nonneg_left (inc_bound pos) (Nat.cast_nonneg (α:=ℝ) current)
  have rounded := up_real (current*incNumerator k) (incDenominator k) (by unfold incDenominator; positivity)
  rw [Nat.cast_mul,mul_div_assoc] at rounded
  have rise := up_real ((current-next)*centeredUpperTicks (k+1)) centeredPrecision (by decide)
  rw [Nat.cast_mul,mul_div_assoc] at rise
  have fall := up_real (next-current) 12001 (by decide)
  rw [Nat.cast_ofNat,div_eq_mul_one_div] at fall
  have upper := mul_le_mul_of_nonneg_left (shifted_upper (k:=k+1) size (by omega))
    (Nat.cast_nonneg (α:=ℝ) (current-next))
  have lower := mul_le_mul_of_nonneg_left (neg_le.mp (shifted_lower (k:=k+1) nonnegative (by omega)))
    (Nat.cast_nonneg (α:=ℝ) (next-current))
  have split : ((current:ℝ)-next)*shiftedError rebate (k+1) =
      ((current-next:ℕ):ℝ)*shiftedError rebate (k+1)+((next-current:ℕ):ℝ)*(-shiftedError rebate (k+1)) := by
    rcases le_total current next with h|h
    · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,Nat.cast_sub h]
      ring
    · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,Nat.cast_sub h]
      ring
  unfold centeredFee
  rw [split,Nat.cast_add,Nat.cast_add]
  linarith only [inc.trans rounded,upper.trans rise,lower.trans fall]

private theorem jump (rebate : ℝ) (i : ℕ) :
    centerStep rebate (3200+(i+1))-centerStep rebate (3200+i) = if i=895 then rebate else 0 := by
  rcases lt_trichotomy i 895 with small | rfl | large
  · have notNext : ¬4096 ≤ 3200+(i+1) := by omega
    have notCurrent : ¬4096 ≤ 3200+i := by omega
    simp [centerStep,notNext,notCurrent,small.ne]
  · simp [centerStep]
  · have next : 4096 ≤ 3200+(i+1) := by omega
    have current : 4096 ≤ 3200+i := by omega
    simp [centerStep,next,current,large.ne']

/-- The old integer budget also covers the centered prime mass plus a
positive, explicit term at the score where the shifted envelope starts. -/
theorem centeredSuffix_rebate_of_le {rebate : ℝ} (nonnegative : 0 ≤ rebate)
    (size : rebate ≤ 222/10000000) (K : ℕ) (room : 896 ≤ K) (f : ℕ → ℕ) :
    (∑ i∈range K,(f (3200+i):ℝ)*(∑ p∈bucket (3200+i) (3200+i+1),(1:ℝ)/p))+
      rebate*f 4095 ≤ centeredSuffix K f := by
  let w₀ : ℕ → ℕ := fun i=>if i<K then f (3200+i) else 0
  let w : ℕ → ℝ := fun i=>w₀ i
  let drift : ℕ → ℝ := fun i=>shiftedError rebate (3200+i)
  let inc (i : ℕ) : ℝ := log (1+1/(3200+i:ℕ))
  let mass (i : ℕ) : ℝ := ∑ p∈bucket (3200+i) (3200+i+1),(1:ℝ)/p
  have bin (i : ℕ) : mass i+(if i=895 then rebate else 0) =
      drift (i+1)-drift i+inc i := by
    unfold mass
    rw [bucket_eq _ _ (by omega) (by omega),bin_eq (Nat.floor_mono (edge_mono (by push_cast; linarith)))]
    unfold drift shiftedError centeredError D inc
    rw [edge_loglog (by omega),edge_loglog (by omega),←jump rebate i]
    have kp : 0 < ((3200+i:ℕ):ℝ) := by positivity
    have ks : 0 < ((3200+(i+1):ℕ):ℝ) := by positivity
    have ratio : ((3200+(i+1):ℕ):ℝ)/(3200+i:ℕ)=1+1/(3200+i:ℕ) := by
      field_simp
      push_cast
      ring
    rw [←ratio,Real.log_div ks.ne' kp.ne']
    simp only [Nat.add_assoc]
    ring
  have bump_sum : (∑ i∈range K,(f (3200+i):ℝ)*(if i=895 then rebate else 0)) =
      rebate*f 4095 := by
    rw [sum_eq_single 895]
    · simpa only [ite_true,Nat.reduceAdd] using mul_comm (f 4095:ℝ) rebate
    · intro i _ different
      simp [different]
    · have live : 895∈range K := mem_range.mpr (by omega)
      exact fun missing=>False.elim (missing live)
  have grouped := abel_identity w drift K
  have last : w K=0 := by simp [w,w₀]
  have first : drift 0=0 := by
    simp only [drift,Nat.add_zero,shiftedError,centered_error_initial,centerStep]
    norm_num
  rw [last,first,zero_mul,mul_zero,add_zero,sub_zero] at grouped
  calc
    _ = (∑ i∈range K,w i*inc i) + ∑ i∈range K,w i*(drift (i+1)-drift i) := by
      rw [←bump_sum,←sum_add_distrib,←sum_add_distrib]
      apply sum_congr rfl
      intro i hi
      rw [←mul_add,bin,mul_add,add_comm]
      simp [w,w₀,mem_range.mp hi]
    _ ≤ _ := by
      rw [grouped,←sum_add_distrib,centeredSuffix,Nat.cast_sum]
      apply sum_le_sum
      intro i _
      simpa only [w,drift,inc,Nat.add_assoc] using
        shifted_fee (current:=w₀ i) (next:=w₀ (i+1)) nonnegative size (show 3200 ≤ 3200+i by omega)

theorem centeredSuffix_rebate (K : ℕ) (room : 896 ≤ K) (f : ℕ → ℕ) :
    (∑ i∈range K,(f (3200+i):ℝ)*(∑ p∈bucket (3200+i) (3200+i+1),(1:ℝ)/p))+
      centeredRebate*f 4095 ≤ centeredSuffix K f :=
  centeredSuffix_rebate_of_le (by norm_num [centeredRebate]) (by norm_num [centeredRebate]) K room f

/-- The early reciprocal banks and the centered suffix with a constant shift. -/
theorem rebated_rough15_cost {rebate : ℝ} (nonnegative : 0 ≤ rebate)
    (size : rebate ≤ 222/10000000) {K : ℕ} (room : 896≤K) (fee : ℕ → ℕ) :
    (∑ p∈bucket 1920 (3200+K),(fee (smallScore p):ℝ)/p)+rebate*fee 4095 ≤
      ((lowWord (fun k=>if k<1920 then 0 else fee k)+middleWord fee+centeredSuffix K fee:ℕ):ℝ) := by
  let trim : ℕ → ℕ := fun k=>if k<1920 then 0 else fee k
  have low := complete_low trim
  change (∑ p∈bucket 1600 2816,(trim (smallScore p):ℝ)/p) ≤ lowWord trim at low
  rw [split_bucket (a:=1600) (b:=1920) (c:=2816) (by decide) (by decide),
    sum_union (disjoint_bucket 1600 1920 2816)] at low
  have zero : (∑ p∈bucket 1600 1920,(trim (smallScore p):ℝ)/p)=0 := by
    apply sum_eq_zero
    intro p hp
    simp [trim,(score_members.mp hp).2.2]
  rw [zero,zero_add] at low
  have untrim (p : ℕ) (hp : p∈bucket 1920 2816) : trim (smallScore p)=fee (smallScore p) := by
    simp [trim,not_lt_of_ge (score_members.mp hp).2.1]
  have pointwise : ∀ p∈bucket 1920 2816,(trim (smallScore p):ℝ)/p=(fee (smallScore p):ℝ)/p := by
    intro p hp
    rw [untrim p hp]
  rw [sum_congr rfl pointwise] at low
  have middle := complete_middle fee
  change (∑ p∈bucket 2816 3200,(fee (smallScore p):ℝ)/p) ≤ middleWord fee at middle
  have tail := centeredSuffix_rebate_of_le nonnegative size K room fee
  rw [←fee_buckets] at tail
  rw [split_bucket (a:=1920) (b:=3200) (c:=3200+K) (by decide) (by omega),
    sum_union (disjoint_bucket 1920 3200 (3200+K)),
    split_bucket (a:=1920) (b:=2816) (c:=3200) (by decide) (by decide),
    sum_union (disjoint_bucket 1920 2816 3200)]
  simpa only [Nat.cast_add,add_assoc,trim] using add_le_add (add_le_add low middle) tail

theorem first_narrow_of_rebated_middle_prices {n : ℕ} (band : InFiniteScore 30812 30813 n) (f : ℕ → ℕ)
    (budget : ((lowWord (fun k=>if k<1602 then 0 else f k)+middleWord f+centeredSuffix 23300 f:ℕ):ℝ) ≤
      542709179422+centeredRebate*f 4095)
    (quotes : ∀ A, A=n^2 ∨ A=n*(n+1) → ∀ p ∈ bucket 1602 26500,
      (p:ℝ)*((Grid.Q:ℝ)/«width» n)*localFee n A p 5793 (61626:ℕ) (30341:ℕ)/(30341:ℕ) ≤
        f (smallScore p)) : HoldsAt n := by
  apply EvenSeed.first_narrow_of_split_debit (cut:=26500) (cost:=542709179422) (tailCost:=7959552334)
    band (by decide) (by decide) _
    (fun A _=>by simpa only [Nat.cast_ofNat] using EvenSeed.first_narrow_extended_tail_debit (A:=A) band)
    (by decide +kernel)
  intro A side
  have physical : (∑ p∈bucket 1602 26500,
      (Grid.Q:ℝ)/«width» n*localFee n A p 5793 (61626:ℕ) (30341:ℕ)/(30341:ℕ)) ≤
      ∑ p∈bucket 1602 26500,(f (smallScore p):ℝ)/p := by
    apply sum_le_sum
    intro p hp
    have prime := (score_members.mp hp).1
    apply (le_div_iff₀ (Nat.cast_pos.mpr prime.pos)).mpr
    convert quotes A side p hp using 1
    ring
  have lo := middle_fees_sound 0 f
  have zero : centeredSuffix 0 f=0 := by simp [centeredSuffix]
  rw [Nat.add_zero,zero,Nat.add_zero] at lo
  have hi := centeredSuffix_rebate 23300 (by decide) f
  rw [←fee_buckets,show (3200+23300:ℕ)=26500 by decide] at hi
  have split := split_bucket (a:=1602) (b:=3200) (c:=26500) (by decide) (by decide)
  have apart := disjoint_bucket 1602 3200 26500
  rw [split,sum_union apart,sum_union apart] at physical
  rw [split,sum_union apart]
  push_cast at lo budget
  linarith only [physical,lo,hi,budget]

#print axioms centered_anchor_drop
#print axioms centered_error_sharper_upper
#print axioms centeredSuffix_rebate_of_le
#print axioms centeredSuffix_rebate
#print axioms rebated_rough15_cost
#print axioms first_narrow_of_rebated_middle_prices

end OppermannP2.HalfTerminalQuadratic
