import SharedQuoteGeometry
import Shared590Reserve
import SharedFeeCorrelation
import PromotedCountBound
import Mathlib.NumberTheory.Harmonic.Bounds
import SharpCenteredFee
import OppermannP2.HalfTerminalBankReplay

/-! The fixed-height payments for the extended stopped sieve. All integer
funding is kept at the common scale of the head chord and tail convolution. -/

namespace OppermannP2.FiniteFeeChord

open Finset LegendreP2
open LegendreP2.Elementary (up)
open LegendreP2.FiniteSieve (smallScore)
open LegendreP2.MarkBuckets (bucket)
open LegendreP2.FiniteTriangle (up_real)
open Joint.PrimeSegments (scoreAt recorded)
open HalfTerminalFive (TentCountAt)
open HalfJoint (grossWord squareWordsOdd)
open HalfTerminalQuadratic (centeredPrecision lowWord middleWord fourFees sharperUpperTicks
  centeredLowerDivisor incNumerator incDenominator sharpFee)
open private physical_bucket from OppermannP2.HalfTerminalFiveCenteredCost
open private split_bucket disjoint_bucket from OppermannP2.HalfTerminalQuadraticBankFees
open private cut₁ cut₂ from OppermannP2.HalfTerminalQuadraticBankFees
open private sum_bank reciprocal_scores_unique bankFee from OppermannP2.HalfTerminalBankReplay
open private fee_buckets score_members from OppermannP2.HalfTerminalQuadraticRowCost

def paymentScale : ℕ := 131*10^12
def rowHeight (i : ℕ) : ℕ := rowUpper i-400
def rowRebate (i : ℕ) : ℕ := rowUpper i-1200
def paymentBase : ℕ := 508453862894
def paymentCount : ℕ := up (2*Grid.Q) 3421467
def paymentSquare : ℕ := up (2*Grid.Q) (2^50)
def paymentSquareMain : ℕ := up (Grid.Q*(1792-800+256)) (5*2^14)

/-- A head amount here already includes the centered and reciprocal-bank
components, both at scale 10^12. The tail readout has the same scale. -/
def paymentAmount (headFirst headLast edge tail i : ℕ) : ℕ :=
  (131-i)*headFirst+i*headLast+131*(edge+tail)

/-- This includes room for rounding each normalized quote upward. -/
def paymentDebit (headFirst headLast edge tail i : ℕ) : ℕ :=
  up (paymentAmount headFirst headLast edge tail i) (paymentScale*rowHeight i)+300

private def fundingLine (headFirst headLast edge : ℕ) (i : ℤ) : ℤ :=
  let y := 33168+32*i
  (paymentScale:ℤ)*(((paymentBase:ℤ)-paymentCount-paymentSquare)*(y-800)
    -paymentSquareMain-1000*y)
    -((131-i)*headFirst+i*headLast)-131*edge

private theorem scaledCeiling {num factor divisor amount : ℕ} (positive : 0 < factor)
    (paid : num ≤ factor*amount) :
    up num (factor*divisor)*divisor ≤ amount+divisor := by
  apply (Nat.mul_le_mul_left_iff positive).mp
  calc
    _ = up num (factor*divisor)*(factor*divisor) := by ac_rfl
    _ ≤ num+factor*divisor-1 := Nat.div_mul_le_self _ _
    _ ≤ factor*amount+factor*divisor := by omega
    _ = _ := by rw [Nat.mul_add]

theorem paymentRoom {headFirst headLast edge : ℕ} {tail : ℕ → ℕ}
    (curvature : ∀ j, j+2 ≤ 131 → -(2962386830*10^12:ℤ) ≤ (tail (j+2):ℤ)-2*(tail (j+1):ℤ)+(tail j:ℤ))
    (first : (21430686245358:ℤ)*paymentScale ≤ fundingLine headFirst headLast edge 0-131*tail 0)
    (last : (4123224343835:ℤ)*paymentScale ≤ fundingLine headFirst headLast edge 131-131*tail 131)
    {i : ℕ} (inside : i ≤ 131) :
    paymentDebit headFirst headLast edge (tail i) i+
      squareWordsOdd (rowLower i) (rowUpper i) 14 (rowHeight i) Grid.Q+paymentCount ≤ grossWord paymentBase (rowUpper i) (rowHeight i) := by
  let line := fundingLine headFirst headLast edge
  have affine (j : ℤ) : line j=line 0+(line 1-line 0)*j := by
    dsimp only [line,fundingLine]
    ring
  have first' : (21430686245358:ℤ)*paymentScale ≤ line 0-131*tail 0 := first
  have last' : (4123224343835:ℤ)*paymentScale ≤ line 0+(line 1-line 0)*131-131*tail 131 := by
    rw [←affine]
    exact last
  have paid := affine_funding_through_590 (scale:=(paymentScale:ℤ))
    (tail:=fun j => 131*(tail j:ℤ)) (funding:=line 0) (growth:=line 1-line 0)
    (by norm_num [paymentScale]) (fun j hj => by
      have changePrice := mul_le_mul_of_nonneg_left (curvature j hj) (by norm_num : (0:ℤ) ≤ 131)
      norm_num [paymentScale] at changePrice ⊢
      linarith only [changePrice]) first' last' inside
  rw [←affine] at paid
  have height : rowHeight i=33168+32*i := by unfold rowHeight rowUpper rowLower; omega
  have rebate : rowRebate i=32368+32*i := by unfold rowRebate rowUpper rowLower; omega
  have rebateDef : 3*rowHeight i-2*rowUpper i=rowRebate i := by
    unfold rowHeight rowRebate rowUpper rowLower
    omega
  have yPositive : 0 < rowHeight i := by omega
  have scalePositive : 0 < paymentScale := by decide
  have denominatorPositive := Nat.mul_pos scalePositive yPositive
  have savings : min 50 ((rowLower i-1)/128-HalfGreaves.cubeExponent (rowUpper i))=50 := by
    have lower : 261 ≤ (rowLower i-1)/128 := by unfold rowLower; omega
    have upper : HalfGreaves.cubeExponent (rowUpper i) ≤ 197 := by
      unfold HalfGreaves.cubeExponent up rowUpper rowLower
      omega
    exact min_eq_left (by omega)
  have squareDef :
      squareWordsOdd (rowLower i) (rowUpper i) 14 (rowHeight i) Grid.Q =
        up (Grid.Q*(1792-800+256)) (5*2^14*rowHeight i)+
        up (2*Grid.Q*rowRebate i) (2^50*rowHeight i) := by
    unfold squareWordsOdd
    rw [savings,rebateDef,show 2*rowUpper i-2*rowHeight i=800 by
      unfold rowHeight rowUpper rowLower; omega]
  have squareMainBound :
      up (Grid.Q*(1792-800+256)) (5*2^14*rowHeight i)*rowHeight i ≤ paymentSquareMain+rowHeight i := by
    exact scaledCeiling (by decide : (0:ℕ) < 5*2^14)
      ((ceilDiv_le_iff_le_mul (by decide : (0:ℕ) < 5*2^14)).mp le_rfl)
  have squareEndBound :
      up (2*Grid.Q*rowRebate i) (2^50*rowHeight i)*rowHeight i ≤ paymentSquare*rowRebate i+rowHeight i := by
    have rounded : 2*Grid.Q ≤ (2^50)*paymentSquare :=
      (ceilDiv_le_iff_le_mul (by decide : (0:ℕ) < 2^50)).mp le_rfl
    exact scaledCeiling (by decide : (0:ℕ) < 2^50)
      ((Nat.mul_le_mul_right (rowRebate i) rounded).trans_eq
        (Nat.mul_assoc (2^50) paymentSquare (rowRebate i)))
  have debitBound :
      paymentDebit headFirst headLast edge (tail i) i*(paymentScale*rowHeight i) ≤ paymentAmount headFirst headLast edge (tail i) i+301*(paymentScale*rowHeight i) := by
    unfold paymentDebit up
    rw [Nat.add_mul]
    have bound := Nat.div_mul_le_self
      (paymentAmount headFirst headLast edge (tail i) i+paymentScale*rowHeight i-1)
      (paymentScale*rowHeight i)
    omega
  have rebateLE : rowRebate i ≤ rowHeight i := by omega
  have countBound := Nat.mul_le_mul_left paymentCount rebateLE
  have rawBudget :
      paymentAmount headFirst headLast edge (tail i) i+
        paymentScale*(paymentCount*rowHeight i+paymentSquare*rowRebate i+paymentSquareMain+
          303*rowHeight i) ≤ paymentScale*(paymentBase*rowRebate i) := by
    have quantity : 0 ≤ (93044213:ℤ)*(33168+32*(i:ℤ))*paymentScale := by positivity
    have yCast : (rowHeight i:ℤ)=33168+32*(i:ℤ) := by rw [height]; push_cast; rfl
    have rCast : (rowRebate i:ℤ)=33168+32*(i:ℤ)-800 := by rw [rebate]; push_cast; ring
    have raw : (paymentAmount headFirst headLast edge (tail i) i:ℤ)+
        (paymentScale:ℤ)*(paymentCount*rowHeight i+paymentSquare*rowRebate i+
          paymentSquareMain+303*rowHeight i) ≤ (paymentScale:ℤ)*(paymentBase*rowRebate i) := by
      unfold line fundingLine at paid
      unfold paymentAmount
      push_cast [Nat.cast_sub inside]
      rw [yCast,rCast]
      norm_num [paymentScale,paymentCount,paymentSquare,paymentSquareMain,Grid.Q,up] at paid ⊢
      linarith only [paid,quantity,Int.natCast_nonneg i]
    exact_mod_cast raw
  have room : (paymentDebit headFirst headLast edge (tail i) i+
      squareWordsOdd (rowLower i) (rowUpper i) 14 (rowHeight i) Grid.Q+paymentCount)*
      (paymentScale*rowHeight i) ≤ paymentScale*(paymentBase*rowRebate i) := by
    rw [squareDef,Nat.add_mul,Nat.add_mul,Nat.add_mul]
    have main : up (Grid.Q*(1792-800+256)) (5*2^14*rowHeight i)*(paymentScale*rowHeight i) ≤ paymentScale*(paymentSquareMain+rowHeight i) := by
      simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
        Nat.mul_le_mul_left paymentScale squareMainBound
    have edgeBound : up (2*Grid.Q*rowRebate i) (2^50*rowHeight i)*(paymentScale*rowHeight i) ≤ paymentScale*(paymentSquare*rowRebate i+rowHeight i) := by
      simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
        Nat.mul_le_mul_left paymentScale squareEndBound
    refine (add_le_add (add_le_add debitBound (add_le_add main edgeBound)) le_rfl).trans ?_
    convert rawBudget using 1
    ring
  unfold grossWord
  rw [rebateDef]
  apply (Nat.le_div_iff_mul_le yPositive).mpr
  apply (Nat.mul_le_mul_left_iff scalePositive).mp
  simpa only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using room

def firstBankNumerator : ℕ := 8227206126161672743152644498244919606
def lastBankNumerator : ℕ := 9333845308484974288087531067589724939
def headFirstPayment : ℕ := 6968714652712477*10^12+6208720743310476935880245791
def headLastPayment : ℕ := 7906074500862872*10^12+6993019021303671340645447400
def tailVariationPayment : ℕ := 172319530480247221366873

theorem paymentRoom590 {tail : ℕ → ℕ}
    (curvature : ∀ j, j+2 ≤ 131 → -(2962386830*10^12:ℤ) ≤ (tail (j+2):ℤ)-2*(tail (j+1):ℤ)+(tail j:ℤ))
    (first : tail 0 ≤ 3258295755441011192443328723)
    (last : tail 131 ≤ 3685362124453824625580436738)
    {i : ℕ} (inside : i ≤ 131) :
    paymentDebit headFirstPayment headLastPayment tailVariationPayment (tail i) i+
      squareWordsOdd (rowLower i) (rowUpper i) 14 (rowHeight i) Grid.Q+paymentCount ≤ grossWord paymentBase (rowUpper i) (rowHeight i) := by
  apply paymentRoom curvature _ _ inside
  · have paid : (tail 0:ℤ) ≤ 3258295755441011192443328723 := by exact_mod_cast first
    norm_num [fundingLine,paymentBase,paymentCount,paymentSquare,paymentSquareMain,paymentScale,
      headFirstPayment,headLastPayment,tailVariationPayment,Grid.Q,up]
    linarith only [paid]
  · have paid : (tail 131:ℤ) ≤ 3685362124453824625580436738 := by exact_mod_cast last
    norm_num [fundingLine,paymentBase,paymentCount,paymentSquare,paymentSquareMain,paymentScale,
      headFirstPayment,headLastPayment,tailVariationPayment,Grid.Q,up]
    linarith only [paid]

def tailOffset (i : ℕ) : ℕ := 32*(131-i)

def sharedFeeNumerator (headFirst headLast tail : ℕ → ℕ) (i k : ℕ) : ℕ :=
  if k < 10721 then (131-i)*headFirst k+i*headLast k
  else if k < rowHeight i then 131*tail (tailOffset i+(k-10721)) else 0

def sharedFee (headFirst headLast tail : ℕ → ℕ) (i k : ℕ) : ℕ :=
  up (sharedFeeNumerator headFirst headLast tail i k) (131*rowHeight i)

theorem sharedFee_pays {headFirst headLast tail : ℕ → ℕ} {i k raw : ℕ}
    (numerator : 131*raw ≤ sharedFeeNumerator headFirst headLast tail i k) :
    raw ≤ rowHeight i*sharedFee headFirst headLast tail i k := by
  have positive : 0 < 131*rowHeight i := by unfold rowHeight rowUpper rowLower; omega
  have rounded : sharedFeeNumerator headFirst headLast tail i k ≤ (131*rowHeight i)*sharedFee headFirst headLast tail i k :=
    (ceilDiv_le_iff_le_mul positive).mp le_rfl
  exact (Nat.mul_le_mul_left_iff (by decide : 0 < (131:ℕ))).mp
    (by simpa only [Nat.mul_assoc] using numerator.trans rounded)

private theorem reciprocalBucketCap {height logBound : ℕ} (fits : height ≤ 128*logBound) :
    (∑ p∈bucket 1792 height,(1:ℝ)/p) ≤ (logBound:ℝ)+1 := by
  have edgeCap : Cutpoints.edge height ≤ ((2:ℕ)^logBound:ℕ) := by
    calc
      _ ≤ Cutpoints.edge (128*logBound:ℕ) := by
        unfold Cutpoints.edge
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        apply div_le_div_of_nonneg_right _ (by norm_num)
        exact_mod_cast fits
      _ = _ := by
        unfold Cutpoints.edge
        rw [show ((128*logBound:ℕ):ℝ)/128=(logBound:ℝ) by push_cast; ring,Real.rpow_natCast]
        simp only [Nat.cast_pow,Nat.cast_ofNat]
  have measured : bucket 1792 height ⊆ Icc 1 ((2:ℕ)^logBound) := by
    intro p hp
    have rewrite := physical_bucket (bits:=14) (Y:=height)
    rw [show 128*14=1792 by decide] at rewrite
    rw [←rewrite,mem_filter] at hp
    obtain ⟨below,prime⟩ := Nat.mem_primesBelow.mp hp.1
    exact mem_Icc.mpr ⟨prime.pos,below.le.trans (Nat.ceil_le.mpr edgeCap)⟩
  have harmonic := harmonic_le_one_add_log ((2:ℕ)^logBound)
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,
    Nat.cast_pow,Nat.cast_ofNat,Real.log_pow] at harmonic
  have total : (∑ m∈Icc 1 ((2:ℕ)^logBound),(m:ℝ)⁻¹) ≤ (logBound:ℝ)+1 := by
    have logarithm : (logBound:ℝ)*Real.log 2 ≤ logBound :=
      mul_le_of_le_one_right (by positivity) (by linarith only [Real.log_two_lt_d9])
    exact harmonic.trans (by linarith only [logarithm])
  simpa only [one_div] using
    (sum_le_sum_of_subset_of_nonneg measured (by intros; positivity)).trans total

private theorem rounding_mass {i : ℕ} (inside : i ≤ 131) :
    (∑ p∈bucket 1792 (rowHeight i),(1:ℝ)/p) ≤ 293 := by
  have rowWidth : rowHeight i ≤ 128*292 := by unfold rowHeight rowUpper rowLower; omega
  have paid := reciprocalBucketCap rowWidth
  exact paid.trans (by norm_num)

theorem debitOfRawMass {headFirst headLast tail : ℕ → ℕ}
    {headFirstBill headLastBill variation tailBill i : ℕ} (inside : i ≤ 131)
    (bill : (∑ p∈bucket 1792 (rowHeight i),
      (sharedFeeNumerator headFirst headLast tail i (smallScore p):ℝ)/p) ≤ (paymentAmount headFirstBill headLastBill variation tailBill i:ℝ)/10^12) :
    (∑ p∈bucket 1792 (rowHeight i),(sharedFee headFirst headLast tail i (smallScore p):ℝ)/p) ≤ paymentDebit headFirstBill headLastBill variation tailBill i := by
  let denominator : ℕ := 131*rowHeight i
  have positive : 0 < denominator := by unfold denominator rowHeight rowUpper rowLower; omega
  have positiveR : 0 < (denominator:ℝ) := by exact_mod_cast positive
  have price (k : ℕ) :
      (sharedFee headFirst headLast tail i k:ℝ) ≤ (sharedFeeNumerator headFirst headLast tail i k:ℝ)/denominator+1 := by
    let num := sharedFeeNumerator headFirst headLast tail i k
    have rounded : up num denominator*denominator ≤ num+denominator :=
      (Nat.div_mul_le_self (num+denominator-1) denominator).trans
        (Nat.sub_le _ _)
    change (up num denominator:ℝ) ≤ _
    have casted : (up num denominator:ℝ)*denominator ≤ (num:ℝ)+denominator := by exact_mod_cast rounded
    calc
      _ ≤ ((num:ℝ)+denominator)/denominator := (le_div_iff₀ positiveR).mpr casted
      _ = _ := by rw [add_div,div_self positiveR.ne']
  have fees : (∑ p∈bucket 1792 (rowHeight i),(sharedFee headFirst headLast tail i (smallScore p):ℝ)/p) ≤ (∑ p∈bucket 1792 (rowHeight i),
        (sharedFeeNumerator headFirst headLast tail i (smallScore p):ℝ)/p)/denominator+
        (∑ p∈bucket 1792 (rowHeight i),(1:ℝ)/p) := by
    rw [div_eq_mul_inv (∑ p∈bucket 1792 (rowHeight i),
      (sharedFeeNumerator headFirst headLast tail i (smallScore p):ℝ)/p) (denominator:ℝ),
      Finset.sum_mul,←sum_add_distrib]
    apply sum_le_sum
    intro p _
    rw [show (sharedFeeNumerator headFirst headLast tail i (smallScore p):ℝ)/p*
        (denominator:ℝ)⁻¹ + (1:ℝ)/p =
        ((sharedFeeNumerator headFirst headLast tail i (smallScore p):ℝ)/denominator+1)/p by ring]
    exact div_le_div_of_nonneg_right (price _) (by positivity)
  have guarded := rounding_mass inside
  have paid := up_real (paymentAmount headFirstBill headLastBill variation tailBill i)
    (paymentScale*rowHeight i) (by unfold paymentScale; unfold denominator at positive; omega)
  have combined := add_le_add (div_le_div_of_nonneg_right bill positiveR.le) guarded
  have rescale : (paymentAmount headFirstBill headLastBill variation tailBill i:ℝ)/10^12/denominator =
      (paymentAmount headFirstBill headLastBill variation tailBill i:ℝ)/
        ((paymentScale*rowHeight i:ℕ):ℝ) := by
    unfold denominator paymentScale
    push_cast
    ring
  rw [rescale] at combined
  unfold paymentDebit
  push_cast
  linarith only [fees.trans combined,paid]

def rawBankCost (head : ℕ → ℕ) : ℕ :=
  lowWord (fun k => if k < 1792 then 0 else head k)+middleWord head

def lowBankTerm (head : ℕ → ℕ) (j : ℕ) : ℕ :=
  head (1792+j)*(Greaves.Bank.numbers (1792+j) (1792+j+1)).2

def middleBankTerm (head : ℕ → ℕ) (j : ℕ) : ℕ :=
  fourFees head (scoreAt j)*(recorded j).upper

def rawBankNumerator (head : ℕ → ℕ) : ℕ :=
  (∑ j∈range 1024,lowBankTerm head j)+∑ j∈range 96,middleBankTerm head j

def lowBankEntry (head : ℕ → ℕ) (entry : LegendreP2.FiniteSieve.ReciprocalBin) : ℕ :=
  if 1792 ≤ entry.score ∧ entry.score < 2816 then head entry.score*entry.mass else 0

/-- Read the verified reciprocal masses in one pass instead of querying
the whole table again for each score. -/
theorem lowBankTerm_eq_entries (head : ℕ → ℕ) :
    (∑ j∈range 1024,lowBankTerm head j) =
      (LegendreP2.FiniteSieve.SimdReciprocal.allBins.map (lowBankEntry head)).sum := by
  have proof := sum_bank 1792 2816 (fun k mass=>head k*mass) (fun k=>Nat.mul_zero _)
    LegendreP2.FiniteSieve.SimdReciprocal.allBins reciprocal_scores_unique
  rw [sum_Ico_eq_sum_range] at proof
  exact proof

def lowBankMass (j : ℕ) : ℕ := (Greaves.Bank.numbers (1792+j) (1792+j+1)).2

/-- Pack the actual Lean reciprocal bank from its sparse entries in one pass. -/
def lowBankPacked (bits : ℕ) : ℕ :=
  (LegendreP2.FiniteSieve.SimdReciprocal.allBins.map
    (lowBankEntry (fun k => (2^bits)^(k-1792)))).sum

theorem lowBankPacked_eq (bits : ℕ) :
    lowBankPacked bits=FourierRadixCertificate.packBits bits 10 lowBankMass := by
  unfold lowBankPacked
  rw [FourierRadixCertificate.packBits_eq,FourierRadixCertificate.pack_eq_sum,
    ←lowBankTerm_eq_entries]
  apply sum_congr rfl
  intro j _
  simp only [lowBankTerm,lowBankMass,show 1792+j-1792=j by omega,Nat.mul_comm]

theorem lowBankNumerator_eq_radix (head : ℕ→ℕ)
    (carryFree : FourierRadixCertificate.pack 1 10 (clippedRates 1024 lowBankMass)*
      FourierRadixCertificate.pack 1 10 (reversedWords 1024 (fun j=>head (1792+j)))<2^160) :
    FourierRadixCertificate.readDigit
      (tailProduct 160 10 1024 (fun j=>head (1792+j)) lowBankMass) 160 1023 =
    ∑ j∈range 1024,lowBankTerm head j := by
  have product := tail_correlation (offset:=0) (fun j=>head (1792+j)) lowBankMass
    (by decide) (by decide) carryFree
  simpa only [lowBankTerm,lowBankMass,Nat.zero_add,Nat.sub_zero,Nat.mul_comm] using product

def lowBankBlockProduct (head : ℕ→ℕ) (block : ℕ) : ℕ :=
  tailProduct 160 7 128 (fun j=>head (1792+128*block+j)) (fun j=>lowBankMass (128*block+j))

theorem lowBankBlockProduct_sound (head : ℕ→ℕ) (block : ℕ)
    (carryFree : FourierRadixCertificate.pack 1 7
        (clippedRates 128 (fun j=>lowBankMass (128*block+j)))*
      FourierRadixCertificate.pack 1 7 (reversedWords 128 (fun j=>head (1792+128*block+j)))<2^160) :
    FourierRadixCertificate.readDigit (lowBankBlockProduct head block) 160 127 =
      ∑ j∈range 128,lowBankTerm head (128*block+j) := by
  have proof := tail_correlation (offset:=0) (fun j=>head (1792+128*block+j))
    (fun j=>lowBankMass (128*block+j)) (by decide) (by decide) carryFree
  simpa only [lowBankBlockProduct,lowBankTerm,lowBankMass,Nat.zero_add,Nat.sub_zero,Nat.mul_comm,Nat.add_assoc]
    using proof

private theorem sum_range_blocks (f : ℕ→ℕ) (count blockSize : ℕ) :
    (∑ j∈range (count*blockSize),f j) =
      ∑ b∈range count,∑ j∈range blockSize,f (b*blockSize+j) := by
  induction count with
  | zero => simp
  | succ count ih => rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ]

theorem lowBankTerm_eq_blocks (head : ℕ→ℕ)
    (checked : ∀ b < 8,FourierRadixCertificate.readDigit (lowBankBlockProduct head b) 160 127 =
      ∑ j∈range 128,lowBankTerm head (128*b+j)) :
    (∑ j∈range 1024,lowBankTerm head j) =
      ∑ b∈range 8,FourierRadixCertificate.readDigit (lowBankBlockProduct head b) 160 127 := by
  rw [show 1024=8*128 by decide,sum_range_blocks]
  exact sum_congr rfl (fun b hb=>by
    simpa only [Nat.mul_comm b 128] using (checked b (mem_range.mp hb)).symm)

private theorem lowBankWindows (head : ℕ → ℕ) :
    lowWord (fun k => if k < 1792 then 0 else head k) =
      ∑ j∈range 1024,up (lowBankTerm head j) (2^70) := by
  unfold lowWord cut₁ cut₂
  rw [show 2816-1600=192+1024 by decide,sum_range_add]
  have zero : (∑ j∈range 192,up ((if 1600+j < 1792 then 0 else head (1600+j))*
      (Greaves.Bank.numbers (1600+j) (1600+j+1)).2) (2^70))=0 := by
    apply sum_eq_zero
    intro j hj
    have before : 1600+j < 1792 := by have := mem_range.mp hj; omega
    rw [ite_eq_left before,zero_mul]
    rfl
  rw [zero,zero_add]
  apply sum_congr rfl
  intro j _
  rw [show 1600+(192+j)=1792+j by omega]
  simp only [lowBankTerm, ite_eq_right (by omega : ¬1792+j < 1792)]

private theorem sumOfRounding {count scale : ℕ} (f : ℕ→ℕ) :
    scale*(∑ j∈range count,up (f j) scale) ≤
      (∑ j∈range count,f j)+count*scale := by
  rw [mul_sum]
  calc
    _ ≤ ∑ j∈range count,(f j+scale) := sum_le_sum (fun j _ => by
      calc
        _ = up (f j) scale*scale := by rw [Nat.mul_comm]
        _ ≤ f j+scale-1 := Nat.div_mul_le_self _ _
        _ ≤ _ := Nat.sub_le _ _)
    _ = _ := by simp [sum_add_distrib]

theorem rawBankCost_le_numerator (head : ℕ → ℕ) :
    rawBankCost head ≤ up (rawBankNumerator head) (2^70)+1120 := by
  have low := sumOfRounding (count:=1024) (scale:=2^70) (lowBankTerm head)
  have middle := sumOfRounding (count:=96) (scale:=2^70) (middleBankTerm head)
  have ceil := (ceilDiv_le_iff_le_mul (by decide : 0<(2:ℕ)^70)).mp
    (show up (rawBankNumerator head) (2^70) ≤ up (rawBankNumerator head) (2^70) from le_rfl)
  apply (Nat.mul_le_mul_left_iff (by decide : 0<(2:ℕ)^70)).mp
  unfold rawBankCost
  rw [lowBankWindows,Nat.mul_add,Nat.mul_add]
  unfold middleWord
  change (2^70)*(∑ j∈range 1024,up (lowBankTerm head j) (2^70))+
      (2^70)*(∑ j∈range 96,up (middleBankTerm head j) (2^70)) ≤
    (2^70)*up (rawBankNumerator head) (2^70)+2^70*1120
  unfold rawBankNumerator at ceil ⊢
  omega

def reciprocalTicks (k : ℕ) : ℕ :=
  up (centeredPrecision*incNumerator k) (incDenominator k)

def riseTicks (k : ℕ) : ℕ := up centeredPrecision (centeredLowerDivisor k)

def laneNumerator (k x y : ℕ) : ℕ :=
  x*reciprocalTicks k+(x-y)*sharperUpperTicks (k+1)+(y-x)*riseTicks (k+1)

def rawCenteredCost (height : ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ j∈range (height-3200), laneNumerator (3200+j) (f (3200+j))
    (if j+1 < height-3200 then f (3200+(j+1)) else 0)

private theorem rawBankCost_sound (head : ℕ → ℕ) :
    (∑ p∈bucket 1792 3200,(head (smallScore p):ℝ)/p) ≤ rawBankCost head := by
  have empty : bucket 3200 3200=∅ := by
    refine eq_empty_iff_forall_notMem.mpr ?_
    intro p hp
    exact (score_members.mp hp).2.2.not_ge (score_members.mp hp).2.1
  have high : (∑ p∈bucket 3200 3200,(head (smallScore p):ℝ)/p) ≤ (0:ℕ) := by
    rw [empty,sum_empty,Nat.cast_zero]
  have bound := HalfTerminalFive.feeMassFrom_le_of_tail (Z:=1792) (Y:=3200) (high:=0)
    (by decide) (by decide) le_rfl head high
  rw [Nat.add_zero] at bound
  exact bound

private theorem scaled_sharpFee_le {k x y : ℕ} (early : 3200 ≤ k) :
    sharpFee k (centeredPrecision*x) (centeredPrecision*y) ≤ laneNumerator k x y := by
  have reciprocalPositive : 0 < incDenominator k := by
    unfold incDenominator
    positivity
  have risePositive : 0 < centeredLowerDivisor (k+1) := by
    unfold centeredLowerDivisor
    split <;> decide
  have reciprocalBound : up (centeredPrecision*x*incNumerator k) (incDenominator k) ≤ x*reciprocalTicks k := by
    have base : centeredPrecision*incNumerator k ≤ incDenominator k*reciprocalTicks k :=
      (ceilDiv_le_iff_le_mul reciprocalPositive).mp le_rfl
    apply (ceilDiv_le_iff_le_mul reciprocalPositive).mpr
    simpa only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using Nat.mul_le_mul_left x base
  have riseBound : up (centeredPrecision*(y-x)) (centeredLowerDivisor (k+1)) ≤ (y-x)*riseTicks (k+1) := by
    have base : centeredPrecision ≤ centeredLowerDivisor (k+1)*riseTicks (k+1) :=
      (ceilDiv_le_iff_le_mul risePositive).mp le_rfl
    apply (ceilDiv_le_iff_le_mul risePositive).mpr
    simpa only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using Nat.mul_le_mul_left (y-x) base
  have mulCeil (n : ℕ) : up (centeredPrecision*n) centeredPrecision=n := by
    have positive : 0 < centeredPrecision := by decide
    unfold up
    rw [show centeredPrecision*n+centeredPrecision-1=(centeredPrecision-1)+n*centeredPrecision by
      rw [Nat.mul_comm]; omega]
    rw [Nat.add_mul_div_right _ _ positive,Nat.div_eq_of_lt (by omega : centeredPrecision-1 < centeredPrecision),zero_add]
  unfold sharpFee laneNumerator
  rw [←Nat.mul_sub_left_distrib,←Nat.mul_sub_left_distrib,
    Nat.mul_assoc centeredPrecision (x-y) (sharperUpperTicks (k+1)),mulCeil]
  exact add_le_add (add_le_add reciprocalBound le_rfl) riseBound

private theorem rawCenteredCost_sound {height : ℕ} (live : 3200 ≤ height) (f : ℕ → ℕ) :
    (centeredPrecision:ℝ)*(∑ p∈bucket 3200 height,(f (smallScore p):ℝ)/p) ≤ rawCenteredCost height f := by
  let big := fun k => centeredPrecision*f k
  have directed := HalfTerminalQuadratic.sharpSuffix_bucket_sound live big
  have cost : HalfTerminalQuadratic.sharpSuffix (height-3200) big ≤ rawCenteredCost height f := by
    unfold HalfTerminalQuadratic.sharpSuffix rawCenteredCost
    apply sum_le_sum
    intro j hj
    have before := mem_range.mp hj
    dsimp only
    rw [ite_eq_left before]
    have follow : (if j+1 < height-3200 then big (3200+(j+1)) else 0)=
        centeredPrecision*(if j+1 < height-3200 then f (3200+(j+1)) else 0) := by
      by_cases valid : j+1 < height-3200 <;> simp [big, valid]
    rw [follow]
    exact scaled_sharpFee_le (by omega)
  have total := directed.trans (Nat.cast_le.mpr cost)
  simpa only [big,Nat.cast_mul,mul_sum,mul_div_assoc] using total

/-- The reciprocal-bank terms are linear in the two endpoint columns.
Only the centered part needs a bound on differences of adjacent quotes. -/
theorem rawMassOfCentered {headFirst headLast tail : ℕ→ℕ}
    {headFirstBill headLastBill variation tailBill i : ℕ} (inside : i ≤ 131)
    (first : centeredPrecision*rawBankCost headFirst ≤ headFirstBill)
    (last : centeredPrecision*rawBankCost headLast ≤ headLastBill)
    (center : rawCenteredCost (rowHeight i) (sharedFeeNumerator headFirst headLast tail i) ≤ (131-i)*(headFirstBill-centeredPrecision*rawBankCost headFirst)+
        i*(headLastBill-centeredPrecision*rawBankCost headLast)+131*(variation+tailBill)) :
    (∑ p∈bucket 1792 (rowHeight i),
      (sharedFeeNumerator headFirst headLast tail i (smallScore p):ℝ)/p) ≤ (paymentAmount headFirstBill headLastBill variation tailBill i:ℝ)/10^12 := by
  let numerator := sharedFeeNumerator headFirst headLast tail i
  have live : 3200 ≤ rowHeight i := by unfold rowHeight rowUpper rowLower; omega
  have headEq :
      (∑ p∈bucket 1792 3200,(numerator (smallScore p):ℝ)/p) =
        ((131-i:ℕ):ℝ)*(∑ p∈bucket 1792 3200,(headFirst (smallScore p):ℝ)/p)+
          (i:ℝ)*(∑ p∈bucket 1792 3200,(headLast (smallScore p):ℝ)/p) := by
    rw [mul_sum,mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro p hp
    have head : smallScore p < 10721 := (score_members.mp hp).2.2.trans (by decide)
    simp only [numerator,sharedFeeNumerator,ite_eq_left head,Nat.cast_add,Nat.cast_mul,add_div,mul_div_assoc]
  have headBound := add_le_add
    (mul_le_mul_of_nonneg_left (rawBankCost_sound headFirst) (by positivity : 0 ≤ ((131-i:ℕ):ℝ)))
    (mul_le_mul_of_nonneg_left (rawBankCost_sound headLast) (by positivity : 0 ≤ (i:ℝ)))
  have centerBound := (rawCenteredCost_sound live numerator).trans (Nat.cast_le.mpr center)
  rw [split_bucket (b:=3200) (by decide) live,sum_union (disjoint_bucket 1792 3200 _),headEq]
  apply (le_div_iff₀ (by norm_num : (0:ℝ) < 10^12)).mpr
  have scaleEq : (centeredPrecision:ℝ)=10^12 := by norm_num [centeredPrecision]
  push_cast [Nat.cast_sub first,Nat.cast_sub last,paymentAmount] at centerBound ⊢
  rw [scaleEq] at centerBound
  simp only [numerator] at centerBound
  nlinarith only [centerBound,mul_le_mul_of_nonneg_right headBound (by norm_num : (0:ℝ) ≤ 10^12)]

private theorem blend_sub_le (left right x y x' y' : ℕ) :
    left*x+right*x'-(left*y+right*y') ≤ left*(x-y)+right*(x'-y') := by
  have lower := Nat.mul_le_mul_left left (show x ≤ x-y+y by omega)
  have upper := Nat.mul_le_mul_left right (show x' ≤ x'-y'+y' by omega)
  rw [Nat.mul_add] at lower upper
  omega

private theorem lane_blend (k left right x y x' y' : ℕ) :
    laneNumerator k (left*x+right*x') (left*y+right*y') ≤ left*laneNumerator k x y+right*laneNumerator k x' y' := by
  have fall := Nat.mul_le_mul_right (sharperUpperTicks (k+1)) (blend_sub_le left right x y x' y')
  have rise := Nat.mul_le_mul_right (riseTicks (k+1)) (blend_sub_le left right y x y' x')
  unfold laneNumerator
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at *
  omega

def headCenteredPayment (head : ℕ → ℕ) : ℕ :=
  (∑ j∈range 7520,laneNumerator (3200+j) (head (3200+j)) (head (3200+(j+1))))+
    head 10720*reciprocalTicks 10720

def tailValue (tail : ℕ → ℕ) (j : ℕ) : ℕ := if j < 26639 then tail j else 0

def directionalVariation (a b fall rise : ℕ) : ℕ := (a-b)*fall+(b-a)*rise

def tailVariation (tail : ℕ → ℕ) : ℕ :=
  ∑ j∈range 26639,directionalVariation (tailValue tail j) (tailValue tail (j+1)) 2 (riseTicks 10721)

def tailMoment (tail : ℕ → ℕ) (i : ℕ) : ℕ :=
  ∑ j∈range (rowHeight i-10721),reciprocalTicks (10721+j)*tail (tailOffset i+j)

theorem tailMoment_eq_radix {tail : ℕ → ℕ} {i : ℕ} (inside : i ≤ 131)
    (carryFree : FourierRadixCertificate.pack 1 15
        (clippedRates 26639 (fun j=>reciprocalTicks (10721+j)))*
      FourierRadixCertificate.pack 1 15 (reversedWords 26639 tail) < 2^128) :
    FourierRadixCertificate.readDigit (tailProduct 128 15 26639 tail
      (fun j=>reciprocalTicks (10721+j))) 128 (26638-tailOffset i) = tailMoment tail i := by
  have aligned : 26639-tailOffset i=rowHeight i-10721 := by
    unfold tailOffset rowHeight rowUpper rowLower
    omega
  have fits : tailOffset i < 26639 := by unfold tailOffset; omega
  simpa only [tailMoment,aligned] using
    tail_correlation (offset:=tailOffset i) tail (fun j=>reciprocalTicks (10721+j))
      (by decide) fits carryFree

private theorem tail_drop_ticks {k : ℕ} (low : 10721 ≤ k) (high : k ≤ 37360) :
    sharperUpperTicks k ≤ 2 := by
  unfold sharperUpperTicks
  rw [ite_eq_right (by omega)]
  apply (min_le_right _ _).trans
  apply (ceilDiv_le_iff_le_mul (by positivity)).mpr
  by_cases early : k < 12288
  · have p : (2:ℕ)^41 ≤ 2^(k/256) := Nat.pow_le_pow_right (by decide) (by omega)
    have a := Nat.mul_le_mul_right centeredPrecision (Nat.mul_le_mul_left (4*69315) early.le)
    have b := Nat.mul_le_mul_left (100*100000*128*2) p
    norm_num [centeredPrecision] at a b ⊢
    omega
  · have p : (2:ℕ)^48 ≤ 2^(k/256) := Nat.pow_le_pow_right (by decide) (by omega)
    have a := Nat.mul_le_mul_right centeredPrecision (Nat.mul_le_mul_left (4*69315) high)
    have b := Nat.mul_le_mul_left (100*100000*128*2) p
    norm_num [centeredPrecision] at a b ⊢
    omega

private theorem tail_rise_ticks {k : ℕ} (low : 10721 ≤ k) :
    riseTicks k=riseTicks 10721 := by
  unfold riseTicks centeredLowerDivisor
  rw [ite_eq_left (by omega),ite_eq_left (by decide)]

def headTailEdge (headFirst headLast : ℕ → ℕ) (tailBound : ℕ) : ℕ :=
  2*max (headFirst 10720) (headLast 10720)+riseTicks 10721*tailBound

theorem centeredCostOfSharedWords {headFirst headLast tail : ℕ→ℕ} {tailBound i : ℕ}
    (inside : i ≤ 131) (tailMax : ∀ j < 26639,tail j ≤ tailBound) :
    rawCenteredCost (rowHeight i) (sharedFeeNumerator headFirst headLast tail i) ≤ (131-i)*headCenteredPayment headFirst+i*headCenteredPayment headLast+
        131*(tailMoment tail i+tailVariation tail+headTailEdge headFirst headLast tailBound) := by
  let f := sharedFeeNumerator headFirst headLast tail i
  let len := rowHeight i-10721
  let offset := tailOffset i
  have height : 10721 < rowHeight i ∧ rowHeight i ≤ 37360 := by
    unfold rowHeight rowUpper rowLower
    omega
  have endAt : offset+len=26639 := by
    unfold offset tailOffset len rowHeight rowUpper rowLower
    omega
  have next (j : ℕ) :
      (if j+1 < rowHeight i-3200 then f (3200+(j+1)) else 0)=f (3200+(j+1)) := by
    by_cases valid : j+1 < rowHeight i-3200
    · simp [valid]
    · have out : ¬3200+(j+1) < rowHeight i := by omega
      have above : ¬3200+(j+1) < 10721 := by omega
      simp [valid,f,sharedFeeNumerator,out,above]
  have exactCost : rawCenteredCost (rowHeight i) f =
      ∑ j∈range (7520+1+len),laneNumerator (3200+j) (f (3200+j)) (f (3200+(j+1))) := by
    unfold rawCenteredCost
    rw [show rowHeight i-3200=7520+1+len by unfold len; omega]
    apply sum_congr rfl
    intro j _
    rw [←show rowHeight i-3200=7520+1+len by unfold len; omega,next]
  have head (k : ℕ) (live : k < 10721) :
      f k=(131-i)*headFirst k+i*headLast k := by simp [f,sharedFeeNumerator,live]
  have tailWord (j : ℕ) :
      f (10721+j)=131*tailValue tail (offset+j) := by
    by_cases live : j < len
    · have kLive : 10721+j < rowHeight i := by unfold len at live; omega
      have indexLive : offset+j < 26639 := by omega
      simp only [f,sharedFeeNumerator,show ¬10721+j < 10721 by omega,ite_false,
        ite_eq_left kLive,tailValue,ite_eq_left indexLive,offset,
        show 10721+j-10721=j by omega]
    · have kOut : ¬10721+j < rowHeight i := by unfold len at live; omega
      have indexOut : ¬offset+j < 26639 := by omega
      simp [f,sharedFeeNumerator,show ¬10721+j < 10721 by omega,kOut,tailValue,indexOut]
  have firstPart : (∑ j∈range 7520,laneNumerator (3200+j) (f (3200+j)) (f (3200+(j+1)))) ≤ (131-i)*(∑ j∈range 7520,laneNumerator (3200+j) (headFirst (3200+j)) (headFirst (3200+(j+1))))+
      i*(∑ j∈range 7520,laneNumerator (3200+j) (headLast (3200+j)) (headLast (3200+(j+1)))) := by
    rw [mul_sum,mul_sum,←sum_add_distrib]
    apply sum_le_sum
    intro j hj
    have live := mem_range.mp hj
    rw [head _ (by omega),head _ (by omega)]
    exact lane_blend ..
  have headMax : f 10720 ≤ 131*max (headFirst 10720) (headLast 10720) := by
    rw [head _ (by decide)]
    have first := Nat.mul_le_mul_left (131-i)
      (le_max_left (headFirst 10720) (headLast 10720))
    have last := Nat.mul_le_mul_left i (le_max_right (headFirst 10720) (headLast 10720))
    have together := add_le_add first last
    rw [←Nat.add_mul,show 131-i+i=131 by omega] at together
    exact together
  have tailStartMax : f 10721 ≤ 131*tailBound := by
    have live : offset < 26639 := by unfold offset tailOffset; omega
    rw [show 10721=10721+0 by rfl,tailWord,add_zero,tailValue,ite_eq_left live]
    exact Nat.mul_le_mul_left 131 (tailMax offset live)
  have seam : laneNumerator 10720 (f 10720) (f 10721) ≤ ((131-i)*headFirst 10720+i*headLast 10720)*reciprocalTicks 10720+
        131*headTailEdge headFirst headLast tailBound := by
    have falls := Nat.mul_le_mul (show f 10720-f 10721 ≤ 131*max (headFirst 10720) (headLast 10720)
        from (Nat.sub_le ..).trans headMax) (tail_drop_ticks (by decide : 10721 ≤ 10721) (by decide))
    have rises := Nat.mul_le_mul_right (riseTicks 10721)
      ((Nat.sub_le (f 10721) (f 10720)).trans tailStartMax)
    unfold laneNumerator
    rw [←head _ (by decide : 10720 < 10721),Nat.add_assoc]
    apply Nat.add_le_add_left
    calc
      _ ≤ (131*max (headFirst 10720) (headLast 10720))*2+
          (131*tailBound)*riseTicks 10721 := add_le_add falls rises
      _ = _ := by unfold headTailEdge; ring
  have tailPart : (∑ j∈range len,
      laneNumerator (10721+j) (f (10721+j)) (f (10721+(j+1)))) ≤ 131*(tailMoment tail i+tailVariation tail) := by
    have term (j : ℕ) (live : j < len) :
        laneNumerator (10721+j) (f (10721+j)) (f (10721+(j+1))) ≤ 131*(reciprocalTicks (10721+j)*tail (offset+j)+directionalVariation
          (tailValue tail (offset+j)) (tailValue tail (offset+j+1)) 2 (riseTicks 10721)) := by
      rw [tailWord,tailWord]
      have kLive : 10721+j+1 ≤ 37360 := by unfold len at live; omega
      have numberLive : offset+j < 26639 := by omega
      unfold laneNumerator directionalVariation
      rw [tail_rise_ticks (by omega : 10721 ≤ 10721+j+1)]
      simp only [←Nat.mul_sub_left_distrib,Nat.mul_assoc,←Nat.mul_add,
        tailValue,ite_eq_left numberLive,Nat.add_assoc]
      apply Nat.mul_le_mul_left
      have fall := Nat.mul_le_mul_left (tail (offset+j)-(if offset+(j+1) < 26639 then
          tail (offset+(j+1)) else 0)) (tail_drop_ticks (by omega : 10721 ≤ 10721+j+1) kLive)
      simp only [Nat.add_assoc] at fall ⊢
      nlinarith only [fall]
    have varied : (∑ j∈range len,directionalVariation
        (tailValue tail (offset+j)) (tailValue tail (offset+j+1)) 2 (riseTicks 10721)) ≤ tailVariation tail := by
      unfold tailVariation
      rw [←endAt,sum_range_add]
      exact Nat.le_add_left _ _
    calc
      _ ≤ ∑ j∈range len,131*(reciprocalTicks (10721+j)*tail (offset+j)+directionalVariation
          (tailValue tail (offset+j)) (tailValue tail (offset+j+1)) 2 (riseTicks 10721)) :=
        sum_le_sum (fun j hj=>term j (mem_range.mp hj))
      _ ≤ _ := by
        rw [←mul_sum,sum_add_distrib]
        exact Nat.mul_le_mul_left _ (add_le_add le_rfl varied)
  rw [exactCost,sum_range_add _ (7520+1) len,sum_range_succ]
  have total := add_le_add (add_le_add firstPart seam) tailPart
  simp only [show ∀ j:ℕ,3200+(7520+1+j)=10721+j by intro j; omega,
    show ∀ j:ℕ,3200+(7520+1+j+1)=10721+(j+1) by intro j; omega]
  simp only [headCenteredPayment,Nat.mul_add,Nat.add_mul,Nat.add_assoc,Nat.mul_assoc] at total ⊢
  convert total using 1
  ring

theorem firstHeadPayment_of_numerator {head : ℕ→ℕ}
    (bank : rawBankNumerator head ≤ firstBankNumerator)
    (center : headCenteredPayment head ≤ 6208720743310476935880245791) :
    centeredPrecision*rawBankCost head+headCenteredPayment head ≤ headFirstPayment := by
  have amount : (2^70:ℕ)*6968714652711357 ≥ firstBankNumerator := by
    unfold firstBankNumerator
    decide +kernel
  have rounded : up (rawBankNumerator head) (2^70) ≤ 6968714652711357 :=
    (ceilDiv_le_iff_le_mul (by decide : 0<(2:ℕ)^70)).mpr (bank.trans amount)
  have endBank := (rawBankCost_le_numerator head).trans (Nat.add_le_add_right rounded 1120)
  exact add_le_add (Nat.mul_le_mul_left centeredPrecision endBank) center

theorem lastHeadPayment_of_numerator {head : ℕ→ℕ}
    (bank : rawBankNumerator head ≤ lastBankNumerator)
    (center : headCenteredPayment head ≤ 6993019021303671340645447400) :
    centeredPrecision*rawBankCost head+headCenteredPayment head ≤ headLastPayment := by
  have amount : (2^70:ℕ)*7906074500861752 ≥ lastBankNumerator := by
    unfold lastBankNumerator
    decide +kernel
  have rounded : up (rawBankNumerator head) (2^70) ≤ 7906074500861752 :=
    (ceilDiv_le_iff_le_mul (by decide : 0<(2:ℕ)^70)).mpr (bank.trans amount)
  have endBank := (rawBankCost_le_numerator head).trans (Nat.add_le_add_right rounded 1120)
  exact add_le_add (Nat.mul_le_mul_left centeredPrecision endBank) center

theorem sharedWordsDebit590 {headFirst headLast tail : ℕ→ℕ} {tailBound tailBill i : ℕ}
    (inside : i ≤ 131) (tailMax : ∀ j < 26639,tail j ≤ tailBound)
    (first : centeredPrecision*rawBankCost headFirst+headCenteredPayment headFirst ≤ headFirstPayment)
    (last : centeredPrecision*rawBankCost headLast+headCenteredPayment headLast ≤ headLastPayment)
    (variation : tailVariation tail+headTailEdge headFirst headLast tailBound ≤ tailVariationPayment)
    (moment : tailMoment tail i ≤ tailBill) :
    (∑ p∈bucket 1792 (rowHeight i),(sharedFee headFirst headLast tail i (smallScore p):ℝ)/p) ≤ paymentDebit headFirstPayment headLastPayment tailVariationPayment tailBill i := by
  apply debitOfRawMass inside
  refine rawMassOfCentered inside (by omega) (by omega) ?_
  refine (centeredCostOfSharedWords inside tailMax).trans ?_
  have left := Nat.mul_le_mul_left (131-i)
    (show headCenteredPayment headFirst ≤ headFirstPayment-centeredPrecision*rawBankCost headFirst by omega)
  have right := Nat.mul_le_mul_left i
    (show headCenteredPayment headLast ≤ headLastPayment-centeredPrecision*rawBankCost headLast by omega)
  have high := Nat.mul_le_mul_left 131 (show tailMoment tail i+tailVariation tail+
      headTailEdge headFirst headLast tailBound ≤ tailVariationPayment+tailBill by omega)
  exact add_le_add (add_le_add left right) high

set_option exponentiation.threshold 35000 in
theorem rowCountOfPayment {i n debit : ℕ} (rowHyp : InFiniteScore (rowLower i) (rowUpper i) n)
    (rough : ∀ a, a=n^2 ∨ a=n*(n+1) →
      (paymentBase:ℝ) ≤ (Grid.Q:ℝ)/HalfJoint.width n *
        ∑ m ∈ SievePointwise.halfSupport n a ((2:ℝ)^14), HalfGreaves.peakWeight n a m)
    (marks : ∀ a, a=n^2 ∨ a=n*(n+1) →
      (Grid.Q:ℝ)/HalfJoint.width n *
        (∑ m ∈ SievePointwise.halfSupport n a ((2:ℝ)^14),
          HalfGreaves.peakWeight n a m*LegendreP2.Joint.marked (2*rowUpper i:ℕ) (rowHeight i) m)/
        rowHeight i ≤ debit)
    (paid : debit+squareWordsOdd (rowLower i) (rowUpper i) 14 (rowHeight i) Grid.Q+paymentCount ≤ grossWord paymentBase (rowUpper i) (rowHeight i)) :
    TentCountAt 3421467 n := by
  have lower : 33536 ≤ rowLower i := by unfold rowLower; omega
  have large : 511 ≤ n := by
    by_contra! small
    have widthBound := Nat.pow_le_pow_left (show n+1 ≤ (2:ℕ)^9 by omega) 128
    rw [←pow_mul] at widthBound
    have firstBound : (2:ℕ)^33536 ≤ 2^rowLower i := Nat.pow_le_pow_right (by decide) lower
    have gap : (2:ℕ)^1152 < 2^33536 := Nat.pow_lt_pow_right (by decide) (by decide)
    exact (not_le_of_gt gap) (firstBound.trans (rowHyp.1.trans widthBound))
  have rebate : 3*rowHeight i-2*rowUpper i=rowRebate i := by
    unfold rowHeight rowRebate rowUpper rowLower
    omega
  have yPositive : 0 < rowHeight i := by unfold rowHeight rowUpper rowLower; omega
  have countPositive : 0 < paymentCount := by decide
  have countPaid : 2*Grid.Q ≤ 3421467*paymentCount :=
    (ceilDiv_le_iff_le_mul (by decide : 0 < (3421467:ℕ))).mp le_rfl
  have ratio : 2*Grid.Q*rowRebate i ≤ 3421467*paymentCount*rowHeight i := by
    have smaller : rowRebate i ≤ rowHeight i := by unfold rowRebate rowHeight; omega
    exact (Nat.mul_le_mul_left _ smaller).trans (Nat.mul_le_mul_right _ countPaid)
  apply HalfTerminalFive.TentCountAt.of_scaled (Nat.mul_pos countPositive yPositive) ratio
  rw [←rebate]
  refine HalfJoint.scaled_counts_of_row_words_odd (bits:=14) large (by omega)
    (by unfold rowUpper; omega) (by decide) yPositive (by unfold rowHeight; omega)
    (by unfold rowHeight rowUpper rowLower; omega) (by unfold rowHeight rowUpper rowLower; omega)
    rowHyp rough marks paid

theorem countOfSharedPayment {headFirst headLast tail : ℕ→ℕ} {projected : ℕ→ℕ}
    {tailBound i n : ℕ} (inside : i ≤ 131)
    (rowHyp : InFiniteScore (rowLower i) (rowUpper i) n)
    (tailMax : ∀ j < 26639,tail j ≤ tailBound)
    (first : centeredPrecision*rawBankCost headFirst+headCenteredPayment headFirst ≤ headFirstPayment)
    (last : centeredPrecision*rawBankCost headLast+headCenteredPayment headLast ≤ headLastPayment)
    (variation : tailVariation tail+headTailEdge headFirst headLast tailBound ≤ tailVariationPayment)
    (moment : tailMoment tail i ≤ projected i)
    (curvature : ∀ j, j+2 ≤ 131 → -(2962386830*10^12:ℤ) ≤ (projected (j+2):ℤ)-2*(projected (j+1):ℤ)+(projected j:ℤ))
    (firstTail : projected 0 ≤ 3258295755441011192443328723)
    (lastTail : projected 131 ≤ 3685362124453824625580436738)
    (rough : ∀ a, a=n^2 ∨ a=n*(n+1) →
      (paymentBase:ℝ) ≤ (Grid.Q:ℝ)/HalfJoint.width n *
        ∑ m∈SievePointwise.halfSupport n a ((2:ℝ)^14),HalfGreaves.peakWeight n a m)
    (quote : ∀ {a p : ℕ}, a=n^2 ∨ a=n*(n+1) → p.Prime → 2^14 ≤ p →
      (p:ℝ) < Cutpoints.edge (rowHeight i) →
      (p:ℝ)*((Grid.Q:ℝ)/HalfJoint.width n)*
        HalfJoint.localFee n a p (2^14:ℕ) (2*rowUpper i:ℕ) (rowHeight i)/(rowHeight i) ≤ sharedFee headFirst headLast tail i (smallScore p)) :
    TentCountAt 3421467 n := by
  refine rowCountOfPayment rowHyp rough ?_ (paymentRoom590 curvature firstTail lastTail inside)
  intro a side
  have mass := HalfTerminalFive.marked_readout_prime_sum_at_bits (bits:=14)
    (sharedFee headFirst headLast tail i)
    (fun _ hm => (Nat.zero_le a).trans_lt (SievePointwise.mem_halfSupport.mp hm).1.1)
    (fun _ pr before edge => quote side pr before edge)
  exact mass.trans (sharedWordsDebit590 inside tailMax first last variation moment)

theorem sharedPaymentRow {n : ℕ} (start : 2^524 ≤ n^2+2*n) (finish : n^2+2*n < 2^590) :
    ∃ i ≤ 131, InFiniteScore (rowLower i) (rowUpper i) n := by
  obtain ⟨lower,upper⟩ := score_range start finish
  let v := (n+1)^128
  let s := Nat.log2 v
  let i := min 131 ((s-33536)/32)
  have positive : 0<v := by dsimp [v]; positivity
  have first : 33536 ≤ s := (Nat.le_log2 positive.ne').mpr lower
  have last : s ≤ 37760 := by
    have edge : (2:ℕ)^s ≤ v := Nat.log2_self_le positive.ne'
    by_contra! tooBig
    have impossible := Nat.pow_lt_pow_right (by decide : (1:ℕ)<2) tooBig
    exact (not_lt_of_ge (edge.trans upper)) impossible
  refine ⟨i,min_le_left ..,?_,?_⟩
  · have lo : rowLower i ≤ s := by
      have step := Nat.mul_le_mul_left 32 (min_le_right 131 ((s-33536)/32))
      have floor := Nat.div_mul_le_self (s-33536) 32
      rw [Nat.mul_comm] at floor
      unfold rowLower i
      omega
    exact (Nat.pow_le_pow_right (by decide) lo).trans (Nat.log2_self_le positive.ne')
  · by_cases rightmost : i=131
    · have eq : rowUpper i=37760 := by rw [rightmost]; rfl
      rw [eq]
      exact upper
    · have whereAt : i=(s-33536)/32 := by unfold i at *; omega
      have hi : s+1 ≤ rowUpper i := by
        rw [rowUpper,rowLower,whereAt]
        omega
      exact (Nat.lt_log2_self).le.trans (Nat.pow_le_pow_right (by decide) hi)

#print axioms countOfSharedPayment
#print axioms tailMoment_eq_radix

end OppermannP2.FiniteFeeChord
