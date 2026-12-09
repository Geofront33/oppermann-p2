import RebasedPayment
import Payment800Funding
import SharedZeroWords

/-! The head and tail payment lemmas only use the interval width and the
position of the first tail score. The specializations below use width 137
or 138 and first tail score 15522. -/

namespace OppermannP2.FiniteFeeChord.Zero800

open Finset LegendreP2
open LegendreP2.Elementary (up)
open LegendreP2.FiniteSieve (smallScore)
open LegendreP2.MarkBuckets (bucket)
open LegendreP2.FiniteTriangle (up_real)
open HalfTerminalQuadratic (centeredPrecision sharperUpperTicks centeredLowerDivisor)
open private lane_blend rawBankCost_sound rawCenteredCost_sound reciprocalBucketCap from RebasedPayment
open private split_bucket disjoint_bucket from OppermannP2.HalfTerminalQuadraticBankFees
open private score_members from OppermannP2.HalfTerminalQuadraticRowCost

def centeredHead (split : ℕ) (head : ℕ→ℕ) : ℕ :=
  (∑ j∈range (split-3201),laneNumerator (3200+j) (head (3200+j)) (head (3200+(j+1))))+
    head (split-1)*reciprocalTicks (split-1)

def tailWordAt (support : ℕ) (tail : ℕ→ℕ) (k : ℕ) : ℕ :=
  if k < support then tail k else 0

def allTailVariation (support fall rise : ℕ) (tail : ℕ→ℕ) : ℕ :=
  ∑ j∈range support,directionalVariation (tailWordAt support tail j)
    (tailWordAt support tail (j+1)) fall rise

def tailPrincipalPart (split len offset : ℕ) (tail : ℕ→ℕ) : ℕ :=
  ∑ j∈range len,reciprocalTicks (split+j)*tail (offset+j)

def headEdge (split fall rise tailBound : ℕ) (head0 head1 : ℕ→ℕ) : ℕ :=
  fall*max (head0 (split-1)) (head1 (split-1))+rise*tailBound

theorem centeredCostOfBlend {split height support offset w0 w1 span fall rise tailBound : ℕ}
    {head0 head1 tail f : ℕ→ℕ}
    (splitHead : 3200 < split) (splitTail : split < height)
    (endAt : offset+(height-split)=support) (widthSum : w0+w1=span)
    (leftWords : ∀ k < split, f k=w0*head0 k+w1*head1 k)
    (rightWords : ∀ j, f (split+j)=span*tailWordAt support tail (offset+j))
    (tailMax : ∀ j < support, tail j ≤ tailBound)
    (fallBound : ∀ k, split ≤ k → k ≤ height → sharperUpperTicks k ≤ fall)
    (riseBound : ∀ k, split ≤ k → k ≤ height → riseTicks k=rise) :
    rawCenteredCost height f ≤ w0*centeredHead split head0+w1*centeredHead split head1+
      span*(tailPrincipalPart split (height-split) offset tail+
        allTailVariation support fall rise tail+headEdge split fall rise tailBound head0 head1) := by
  let len := height-split
  let headLength := split-3201
  have next (j : ℕ) :
      (if j+1 < height-3200 then f (3200+(j+1)) else 0)=f (3200+(j+1)) := by
    by_cases valid : j+1 < height-3200
    · simp [valid]
    · have addr : 3200+(j+1)=split+(3200+(j+1)-split) := by omega
      rw [ite_eq_right valid,addr,rightWords,tailWordAt,ite_eq_right (by omega)]
      simp
  have exactShape : height-3200=headLength+1+len := by unfold headLength len; omega
  have exactCost : rawCenteredCost height f =
      ∑ j∈range (headLength+1+len),laneNumerator (3200+j) (f (3200+j)) (f (3200+(j+1))) := by
    unfold rawCenteredCost
    rw [exactShape]
    apply sum_congr rfl
    intro j _
    rw [←exactShape,next]
  have firstPart : (∑ j∈range headLength,laneNumerator (3200+j) (f (3200+j)) (f (3200+(j+1)))) ≤
      w0*(∑ j∈range headLength,laneNumerator (3200+j) (head0 (3200+j)) (head0 (3200+(j+1))))+
      w1*(∑ j∈range headLength,laneNumerator (3200+j) (head1 (3200+j)) (head1 (3200+(j+1)))) := by
    rw [mul_sum,mul_sum,←sum_add_distrib]
    apply sum_le_sum
    intro j hj
    have live := mem_range.mp hj
    unfold headLength at live
    rw [leftWords _ (by omega),leftWords _ (by omega)]
    exact lane_blend ..
  have headMax : f (split-1) ≤ span*max (head0 (split-1)) (head1 (split-1)) := by
    rw [leftWords _ (by omega),←widthSum,Nat.add_mul]
    exact add_le_add (Nat.mul_le_mul_left w0 (le_max_left ..)) (Nat.mul_le_mul_left w1 (le_max_right ..))
  have tailStartMax : f split ≤ span*tailBound := by
    have live : offset < support := by omega
    have first := rightWords 0
    rw [Nat.add_zero,Nat.add_zero,tailWordAt,ite_eq_left live] at first
    rw [first]
    exact Nat.mul_le_mul_left span (tailMax offset live)
  have atSplit : split-1+1=split := by omega
  have seam : laneNumerator (split-1) (f (split-1)) (f split) ≤
      (w0*head0 (split-1)+w1*head1 (split-1))*reciprocalTicks (split-1)+
        span*headEdge split fall rise tailBound head0 head1 := by
    have falls := Nat.mul_le_mul ((Nat.sub_le (f (split-1)) (f split)).trans headMax)
      (fallBound split le_rfl splitTail.le)
    have rises := Nat.mul_le_mul_right rise ((Nat.sub_le (f split) (f (split-1))).trans tailStartMax)
    unfold laneNumerator
    rw [atSplit,riseBound split le_rfl splitTail.le,←leftWords _ (by omega : split-1 < split),Nat.add_assoc]
    apply Nat.add_le_add_left
    calc
      _ ≤ (span*max (head0 (split-1)) (head1 (split-1)))*fall+(span*tailBound)*rise := add_le_add falls rises
      _ = _ := by unfold headEdge; ring
  have tailPart : (∑ j∈range len,
      laneNumerator (split+j) (f (split+j)) (f (split+(j+1)))) ≤
        span*(tailPrincipalPart split len offset tail+allTailVariation support fall rise tail) := by
    have term (j : ℕ) (live : j < len) :
        laneNumerator (split+j) (f (split+j)) (f (split+(j+1))) ≤
        span*(reciprocalTicks (split+j)*tail (offset+j)+directionalVariation
          (tailWordAt support tail (offset+j)) (tailWordAt support tail (offset+j+1)) fall rise) := by
      rw [rightWords,rightWords]
      have kLive : split+j+1 ≤ height := by unfold len at live; omega
      have laneLive : split ≤ split+j+1 := by omega
      have numberLive : offset+j < support := by omega
      unfold laneNumerator directionalVariation
      rw [riseBound _ laneLive kLive]
      simp only [←Nat.mul_sub_left_distrib,Nat.mul_assoc,←Nat.mul_add,
        tailWordAt,ite_eq_left numberLive,Nat.add_assoc]
      apply Nat.mul_le_mul_left
      have dropped := Nat.mul_le_mul_left (tail (offset+j)-
          (if offset+(j+1) < support then tail (offset+(j+1)) else 0)) (fallBound _ laneLive kLive)
      simp only [Nat.add_assoc] at dropped ⊢
      nlinarith only [dropped]
    have varied : (∑ j∈range len,directionalVariation
        (tailWordAt support tail (offset+j)) (tailWordAt support tail (offset+j+1)) fall rise) ≤
          allTailVariation support fall rise tail := by
      unfold allTailVariation
      rw [←endAt,sum_range_add]
      exact Nat.le_add_left _ _
    calc
      _ ≤ ∑ j∈range len,span*(reciprocalTicks (split+j)*tail (offset+j)+directionalVariation
          (tailWordAt support tail (offset+j)) (tailWordAt support tail (offset+j+1)) fall rise) :=
        sum_le_sum (fun j hj=>term j (mem_range.mp hj))
      _ ≤ _ := by
        rw [←mul_sum,sum_add_distrib]
        exact Nat.mul_le_mul_left _ (add_le_add le_rfl varied)
  rw [exactCost,sum_range_add _ (headLength+1) len,sum_range_succ]
  have total := add_le_add (add_le_add firstPart seam) tailPart
  have headLastScore : 3200+headLength=split-1 := by unfold headLength; omega
  have endScore : 3200+(headLength+1)=split := by unfold headLength; omega
  have tailStart (j : ℕ) : 3200+(headLength+1+j)=split+j := by omega
  have tailNext (j : ℕ) : 3200+(headLength+1+j+1)=split+(j+1) := by omega
  simp only [headLastScore,tailStart,tailNext,endScore]
  simp only [centeredHead,Nat.mul_add,Nat.add_mul,Nat.add_assoc,Nat.mul_assoc] at total ⊢
  convert total using 1
  ring

theorem rawMassOfBlend {height w0 w1 span headBill0 headBill1 tailBill : ℕ}
    {f head0 head1 : ℕ→ℕ}
    (heightLive : 3200 ≤ height)
    (headWords : ∀ k < 3200, f k=w0*head0 k+w1*head1 k)
    (left : centeredPrecision*rawBankCost head0 ≤ headBill0)
    (right : centeredPrecision*rawBankCost head1 ≤ headBill1)
    (center : rawCenteredCost height f ≤
      w0*(headBill0-centeredPrecision*rawBankCost head0)+
      w1*(headBill1-centeredPrecision*rawBankCost head1)+span*tailBill) :
    (∑ p∈bucket 1792 height,(f (smallScore p):ℝ)/p) ≤
      ((w0*headBill0+w1*headBill1+span*tailBill:ℕ):ℝ)/10^12 := by
  have headEq :
      (∑ p∈bucket 1792 3200,(f (smallScore p):ℝ)/p) =
        (w0:ℝ)*(∑ p∈bucket 1792 3200,(head0 (smallScore p):ℝ)/p)+
          (w1:ℝ)*(∑ p∈bucket 1792 3200,(head1 (smallScore p):ℝ)/p) := by
    rw [mul_sum,mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro p hp
    rw [headWords _ (score_members.mp hp).2.2]
    simp only [Nat.cast_add,Nat.cast_mul,add_div,mul_div_assoc]
  have headBound := add_le_add
    (mul_le_mul_of_nonneg_left (rawBankCost_sound head0) (by positivity : 0 ≤ (w0:ℝ)))
    (mul_le_mul_of_nonneg_left (rawBankCost_sound head1) (by positivity : 0 ≤ (w1:ℝ)))
  have centerBound := (rawCenteredCost_sound heightLive f).trans (Nat.cast_le.mpr center)
  rw [split_bucket (b:=3200) (by decide) heightLive,sum_union (disjoint_bucket 1792 3200 _),headEq]
  apply (le_div_iff₀ (by norm_num : (0:ℝ) < 10^12)).mpr
  have scaleEq : (centeredPrecision:ℝ)=10^12 := by norm_num [centeredPrecision]
  push_cast [Nat.cast_sub left,Nat.cast_sub right] at centerBound ⊢
  rw [scaleEq] at centerBound
  nlinarith only [centerBound,mul_le_mul_of_nonneg_right headBound (by norm_num : (0:ℝ) ≤ 10^12)]

theorem debitOfRawMass800 {height span total : ℕ} {f : ℕ→ℕ} (inside : height ≤ 51200)
    (denominatorPositive : 0 < span*height)
    (paid : (∑ p∈bucket 1792 height,(f (smallScore p):ℝ)/p) ≤ (total:ℝ)/10^12) :
    (∑ p∈bucket 1792 height,(up (f (smallScore p)) (span*height):ℝ)/p) ≤
      up total (span*feeTicks*height)+500 := by
  let denominator := span*height
  have positiveR : 0 < (denominator:ℝ) := by exact_mod_cast denominatorPositive
  have price (k : ℕ) : (up (f k) denominator:ℝ) ≤ (f k:ℝ)/denominator+1 := by
    have rounded : up (f k) denominator*denominator ≤ f k+denominator :=
      (Nat.div_mul_le_self (f k+denominator-1) denominator).trans (Nat.sub_le _ _)
    have casted : (up (f k) denominator:ℝ)*denominator ≤ (f k:ℝ)+denominator := by exact_mod_cast rounded
    calc
      _ ≤ ((f k:ℝ)+denominator)/denominator := (le_div_iff₀ positiveR).mpr casted
      _ = _ := by rw [add_div,div_self positiveR.ne']
  have fees : (∑ p∈bucket 1792 height,(up (f (smallScore p)) denominator:ℝ)/p) ≤
      (∑ p∈bucket 1792 height,(f (smallScore p):ℝ)/p)/denominator+
        (∑ p∈bucket 1792 height,(1:ℝ)/p) := by
    rw [div_eq_mul_inv (∑ p∈bucket 1792 height,(f (smallScore p):ℝ)/p) (denominator:ℝ),
      Finset.sum_mul,←sum_add_distrib]
    apply sum_le_sum
    intro p _
    rw [show (f (smallScore p):ℝ)/p*(denominator:ℝ)⁻¹+(1:ℝ)/p=
        ((f (smallScore p):ℝ)/denominator+1)/p by ring]
    exact div_le_div_of_nonneg_right (price _) (by positivity)
  have guarded := reciprocalBucketCap (logBound:=400) inside
  have denomPositive : 0 < span*feeTicks*height := by
    rw [Nat.mul_right_comm]
    exact Nat.mul_pos denominatorPositive (by decide)
  have rounded := up_real total (span*feeTicks*height) denomPositive
  have combined := add_le_add (div_le_div_of_nonneg_right paid positiveR.le) guarded
  have rescale : (total:ℝ)/10^12/denominator=(total:ℝ)/((span*feeTicks*height:ℕ):ℝ) := by
    unfold denominator feeTicks
    push_cast
    ring
  rw [rescale] at combined
  linarith only [fees.trans combined,rounded]

def tailSupport : ℕ := 35678
def tailFallUpper : ℕ := 1
def tailRiseUpper : ℕ := riseTicks headSplit

private theorem actualTailDrop (k : ℕ) (low : headSplit ≤ k) (high : k ≤ 51200) :
    sharperUpperTicks k ≤ tailFallUpper := by
  have anchor : 60 ≤ k/256 := by unfold headSplit at low; omega
  have exp : (2:ℕ)^60 ≤ 2^(k/256) := Nat.pow_le_pow_right (by decide) anchor
  unfold sharperUpperTicks
  rw [ite_eq_right (by unfold headSplit at low; omega)]
  apply (min_le_right _ _).trans
  apply (ceilDiv_le_iff_le_mul (by positivity)).mpr
  unfold tailFallUpper
  rw [Nat.mul_one]
  calc
    _ ≤ 4*69315*51200*centeredPrecision :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ high)
    _ ≤ (100*100000*128)*2^60 := by decide +kernel
    _ ≤ _ := Nat.mul_le_mul_left _ exp

private theorem actualTailRise (k : ℕ) (low : headSplit ≤ k) :
    riseTicks k=tailRiseUpper := by
  unfold tailRiseUpper riseTicks centeredLowerDivisor
  rw [ite_eq_left (by unfold headSplit at low; omega),
    ite_eq_left (by decide : 5120 ≤ headSplit)]

theorem actualTailShape {i : ℕ} (inside : i ≤ maxRow) :
    tailOffset i+(rowHeight i-headSplit)=tailSupport := by
  unfold tailOffset rowHeight rowLo headSplit tailSupport maxRow at *
  omega

theorem actualTailPrincipal_eq_radix {tail : ℕ→ℕ} {i : ℕ} (inside : i ≤ maxRow)
    (carryFree : FourierRadixCertificate.pack 1 16
        (clippedRates tailSupport (fun j=>reciprocalTicks (headSplit+j)))*
      FourierRadixCertificate.pack 1 16 (reversedWords tailSupport tail)<2^128) :
    FourierRadixCertificate.readDigit (tailProduct 128 16 tailSupport tail
      (fun j=>reciprocalTicks (headSplit+j))) 128 (35677-tailOffset i) =
        tailPrincipalPart headSplit (rowHeight i-headSplit) (tailOffset i) tail := by
  have shape := actualTailShape inside
  have aligned : tailSupport-tailOffset i=rowHeight i-headSplit := by omega
  have nonempty : headSplit < rowHeight i := by unfold headSplit rowHeight rowLo; omega
  have fits : tailOffset i < tailSupport := by omega
  have capacity : tailSupport ≤ 2^16 := by unfold tailSupport; omega
  have read := tail_correlation (bits:=128) (height:=16) (len:=tailSupport)
    (offset:=tailOffset i) tail (fun j=>reciprocalTicks (headSplit+j)) capacity fits carryFree
  rw [show tailSupport-1=35677 by rfl,aligned] at read
  exact read

private theorem tailRateBound {k : ℕ} (low : headSplit ≤ k) : reciprocalTicks k ≤ 10^8 := by
  have positive : 0 < k := by unfold headSplit at low; omega
  have scale : centeredPrecision ≤ 10^8*k := by
    unfold centeredPrecision headSplit at *
    omega
  have inc : HalfTerminalQuadratic.incNumerator k ≤ 6*k*k := by
    unfold HalfTerminalQuadratic.incNumerator
    have six : 6 ≤ 6*k*k := Nat.mul_le_mul (Nat.mul_le_mul (le_refl 6) positive) positive
    omega
  unfold reciprocalTicks HalfTerminalQuadratic.incDenominator
  apply (ceilDiv_le_iff_le_mul (by positivity)).mpr
  calc
    _ ≤ centeredPrecision*(6*k*k) := Nat.mul_le_mul_left _ inc
    _ = (6*k*k)*centeredPrecision := Nat.mul_comm _ _
    _ ≤ (6*k*k)*(10^8*k) := Nat.mul_le_mul_left _ scale
    _ = _ := by ring

/-- A coarse bound on the largest tail input suffices for the 128-bit
convolution certificate. It needs no second numerical moment check. -/
theorem tailCarryFreeOfMax800 {tail : ℕ→ℕ}
    (peak : ∀ j < tailSupport, tail j ≤ 4*10^15) :
    FourierRadixCertificate.pack 1 16 (clippedRates tailSupport (fun j=>reciprocalTicks (headSplit+j)))*
      FourierRadixCertificate.pack 1 16 (reversedWords tailSupport tail)<2^128 := by
  have rateRoom :
      FourierRadixCertificate.pack 1 16 (clippedRates tailSupport (fun j=>reciprocalTicks (headSplit+j))) ≤
        2^16*10^8 := by
    rw [FourierRadixCertificate.pack_eq_sum]
    simp only [one_pow,mul_one]
    calc
      _ ≤ ∑ _∈range (2^16),(10^8:ℕ) := sum_le_sum (fun j _ => by
        unfold clippedRates
        split
        · exact tailRateBound (Nat.le_add_right ..)
        · exact Nat.zero_le _)
      _ = _ := by simp
  have tailRoom : FourierRadixCertificate.pack 1 16 (reversedWords tailSupport tail) ≤
      2^16*(4*10^15) := by
    rw [FourierRadixCertificate.pack_eq_sum]
    simp only [one_pow,mul_one]
    calc
      _ ≤ ∑ _∈range (2^16),(4*10^15:ℕ) := sum_le_sum (fun j _ => by
        unfold reversedWords
        split
        next live => exact peak _ (by omega)
        next => exact Nat.zero_le _)
      _ = _ := by simp
  exact (Nat.mul_le_mul rateRoom tailRoom).trans_lt (by decide +kernel)

def endpointCost800 (head : ℕ→ℕ) : ℕ :=
  centeredPrecision*rawBankCost head+centeredHead headSplit head

theorem endpointCost800_ofNumerator {head : ℕ→ℕ} {bank center : ℕ}
    (bankPaid : rawBankNumerator head ≤ bank) (centerPaid : centeredHead headSplit head ≤ center) :
    endpointCost800 head ≤ centeredPrecision*(up bank (2^70)+1120)+center := by
  have bound : up (rawBankNumerator head) (2^70) ≤ up bank (2^70) := by
    apply (ceilDiv_le_iff_le_mul (by decide : 0 < (2:ℕ)^70)).mpr
    exact bankPaid.trans ((ceilDiv_le_iff_le_mul (by decide : 0 < (2:ℕ)^70)).mp le_rfl)
  have rounded := (rawBankCost_le_numerator head).trans (Nat.add_le_add_right bound 1120)
  exact add_le_add (Nat.mul_le_mul_left centeredPrecision rounded) centerPaid

theorem zeroFeeMass800 {b : ChordBill} {head0 head1 tail : ℕ→ℕ} {tailBound projected i : ℕ}
    (inside : i ≤ maxRow) (lower : b.first ≤ i) (upper : i ≤ b.first+b.steps)
    (positive : 0 < b.steps)
    (tailMax : ∀ j < tailSupport,tail j ≤ tailBound)
    (left : endpointCost800 head0 ≤ b.headFirst) (right : endpointCost800 head1 ≤ b.headLast)
    (variation : allTailVariation tailSupport tailFallUpper tailRiseUpper tail+
      headEdge headSplit tailFallUpper tailRiseUpper tailBound head0 head1 ≤ b.variation)
    (moment : tailPrincipalPart headSplit (rowHeight i-headSplit) (tailOffset i) tail ≤ projected) :
    (∑ p∈bucket 1792 (rowHeight i),(fee b.first (b.first+b.steps) head0 head1 tail i (smallScore p):ℝ)/p) ≤
      paymentDebit b projected i := by
  let f := numerator b.first (b.first+b.steps) head0 head1 tail i
  let w0 := b.first+b.steps-i
  let w1 := i-b.first
  have rowBounds : headSplit < rowHeight i ∧ rowHeight i ≤ 51200 := by
    unfold headSplit rowHeight rowLo maxRow at *
    omega
  have rowHeightEq : paymentHeight i=rowHeight i := by unfold paymentHeight rowHeight rowLo; omega
  have headLive : 3200 < headSplit := by decide
  have weights : w0+w1=b.steps := by unfold w0 w1; omega
  have head (k : ℕ) (hk : k < headSplit) : f k=w0*head0 k+w1*head1 k := by
    simp [f,numerator,hk,w0,w1]
  have tailRead (j : ℕ) : f (headSplit+j)=b.steps*tailWordAt tailSupport tail (tailOffset i+j) := by
    have shape := actualTailShape inside
    unfold f numerator tailWordAt
    rw [ite_eq_right (by omega : ¬headSplit+j < headSplit),Nat.add_sub_cancel_left,Nat.add_sub_cancel_left]
    by_cases live : headSplit+j < rowHeight i
    · rw [ite_eq_left live,ite_eq_left (by omega : tailOffset i+j < tailSupport)]
    · rw [ite_eq_right live,ite_eq_right (by omega : ¬tailOffset i+j < tailSupport),Nat.mul_zero]
  have headBank0 : centeredPrecision*rawBankCost head0 ≤ b.headFirst :=
    (Nat.le_add_right ..).trans left
  have headBank1 : centeredPrecision*rawBankCost head1 ≤ b.headLast :=
    (Nat.le_add_right ..).trans right
  have centered0 : centeredHead headSplit head0 ≤ b.headFirst-centeredPrecision*rawBankCost head0 := by
    unfold endpointCost800 at left
    omega
  have centered1 : centeredHead headSplit head1 ≤ b.headLast-centeredPrecision*rawBankCost head1 := by
    unfold endpointCost800 at right
    omega
  have exactCentered := centeredCostOfBlend headLive rowBounds.1 (actualTailShape inside)
    weights head tailRead tailMax (fun k lo hi => actualTailDrop k lo (hi.trans rowBounds.2))
    (fun k lo _ => actualTailRise k lo)
  have upperTail :
      tailPrincipalPart headSplit (rowHeight i-headSplit) (tailOffset i) tail+
        allTailVariation tailSupport tailFallUpper tailRiseUpper tail+
        headEdge headSplit tailFallUpper tailRiseUpper tailBound head0 head1 ≤ b.variation+projected := by
    omega
  have raw := rawMassOfBlend (height:=rowHeight i) (le_trans headLive.le rowBounds.1.le)
    (fun k hk=>head k (hk.trans headLive)) headBank0 headBank1
    (exactCentered.trans (add_le_add (add_le_add (Nat.mul_le_mul_left _ centered0)
      (Nat.mul_le_mul_left _ centered1)) (Nat.mul_le_mul_left _ upperTail)))
  have payable := debitOfRawMass800 rowBounds.2
    (Nat.mul_pos positive (by unfold rowHeight rowLo; omega)) raw
  simpa only [f,fee,Nat.add_sub_cancel_left,paymentDebit,rowHeightEq,rawPaymentAmount,w0,w1,
    Nat.cast_add,Nat.cast_ofNat] using payable

#print axioms zeroFeeMass800

end OppermannP2.FiniteFeeChord.Zero800
