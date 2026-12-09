import Fixed800HeadWords
import Payment800BankTape
import ReverseTailTape
import OppermannP2.HalfTerminalQuadraticCenteredSharpUpper
import OppermannP2.HalfTerminalQuadraticCenteredLower

/-! Eight head columns are charged with the same reciprocal rates and Abel
variation as the common-word proof. The arithmetic reads 65-digit pages. -/

namespace OppermannP2.FiniteFeeChord.Zero800.Fixed

open Finset FourierRadixCertificate
open HalfTerminalQuadratic (centeredPrecision incNumerator incDenominator sharperUpperTicks centeredLowerDivisor fourFees)
open LegendreP2.Elementary (up)

set_option Elab.async false
set_option maxRecDepth 3000
set_option maxHeartbeats 700000

theorem listSum_eq (n : ℕ) (f : ℕ→ℕ) :
    ((List.range n).map f).sum=∑ j∈range n,f j := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ,Finset.sum_range_succ,ih]

private theorem sumBlocks (f : ℕ→ℕ) (n blockSize : ℕ) :
    (∑ j∈range (n*blockSize),f j)=∑ b∈range n,∑ j∈range blockSize,f (b*blockSize+j) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ]

def headPage (word start length : ℕ) : ℕ := (word >>> (160*(start-firstScore))) % 2^(160*length)

theorem headPage_at {word start length j : ℕ} (first : firstScore ≤ start) (inside : j < length) :
    readDigit (headPage word start length) 160 j = readDigit word 160 (start+j-firstScore) := by
  rw [headPage,readDigit_slice inside,show start-firstScore+j=start+j-firstScore by omega]

def tapePrincipal (k : ℕ) : ℕ := up (centeredPrecision*incNumerator k) (incDenominator k)

def tapeLane (k x y : ℕ) : ℕ :=
  x*tapePrincipal k+(x-y)*sharperUpperTicks (k+1)+(y-x)*up centeredPrecision (centeredLowerDivisor (k+1))

private def centeredPage (word b : ℕ) : ℕ :=
  let start := 3200+64*b
  let page := headPage word start 65
  ((List.range 64).map fun j => tapeLane (start+j) (readDigit page 160 j) (readDigit page 160 (j+1))).sum

private def centeredEnd (word : ℕ) : ℕ :=
  let start := 3200+192*64
  let page := headPage word start 34
  ((List.range 33).map fun j => tapeLane (start+j) (readDigit page 160 j) (readDigit page 160 (j+1))).sum+
    readDigit page 160 33*tapePrincipal (headSplit-1)

def centeredTape (word : ℕ) : ℕ :=
  ((List.range 192).map (centeredPage word)).sum+centeredEnd word

theorem centeredTape_eq (word : ℕ) :
    centeredTape word =
      (∑ j∈range (headSplit-3201),tapeLane (3200+j) (readDigit word 160 (3200+j-firstScore))
        (readDigit word 160 (3200+(j+1)-firstScore)))+
      readDigit word 160 (headSplit-1-firstScore)*tapePrincipal (headSplit-1) := by
  let charge := fun j => tapeLane (3200+j) (readDigit word 160 (3200+j-firstScore))
    (readDigit word 160 (3200+(j+1)-firstScore))
  change centeredTape word = (∑ j∈range (192*64+33),charge j)+_
  rw [sum_range_add charge (192*64) 33,sumBlocks charge 192 64]
  unfold centeredTape centeredEnd
  dsimp only
  rw [listSum_eq 192 (centeredPage word),listSum_eq]
  rw [headPage_at (by decide : firstScore ≤ 3200+192*64) (by decide : 33<34)]
  rw [←Nat.add_assoc]
  apply congrArg₂ Nat.add _ rfl
  apply congrArg₂ Nat.add
  · apply sum_congr rfl
    intro b _
    unfold centeredPage
    dsimp only
    rw [listSum_eq]
    apply sum_congr rfl
    intro j hj
    have live := mem_range.mp hj
    have first : firstScore ≤ 3200+64*b := by unfold firstScore; omega
    rw [headPage_at first (by omega : j<65),headPage_at first (by omega : j+1<65)]
    dsimp only [charge]
    rw [show 3200+64*b+j=3200+(b*64+j) by omega,
        show 3200+64*b+(j+1)=3200+(b*64+j+1) by omega]
  · apply sum_congr rfl
    intro j hj
    have live := mem_range.mp hj
    have first : firstScore≤3200+192*64 := by decide
    rw [headPage_at first (by omega : j<34),headPage_at first (by omega : j+1<34)]
    simp only [charge,Nat.add_assoc]

def bankTape (word : ℕ) : ℕ :=
  let page := headPage word firstScore 1408
  let value := readDigit page 160
  ((List.range 1024).map fun j => value j * lowRate j).sum+
    ((List.range 96).map fun j => fourFees value (1024+4*j)*middleRate j).sum

def headCostTape (word : ℕ) : ℕ := centeredPrecision*(up (bankTape word) (2^70)+1120)+centeredTape word

def headCostCap : ℕ → ℕ → ℕ
  | 0, 0 => 14728125165865226532867117326
  | 0, 1 => 16554391763644056613558011319
  | 1, 0 => 16554216599955588936828233819
  | 1, 1 => 18433947756253192501352787129
  | 2, 0 => 18433846682438853683527880547
  | 2, 1 => 20346631255433931856404436373
  | 3, 0 => 20346571080947525503691024645
  | 3, 1 => 22286996941693152412287731288
  | _, _ => 0

set_option maxRecDepth 50000
set_option maxHeartbeats 0

private theorem head00Paid : headCostTape head00 ≤ headCostCap 0 0 := by decide +kernel
private theorem head01Paid : headCostTape head01 ≤ headCostCap 0 1 := by decide +kernel
private theorem head10Paid : headCostTape head10 ≤ headCostCap 1 0 := by decide +kernel
private theorem head11Paid : headCostTape head11 ≤ headCostCap 1 1 := by decide +kernel
private theorem head20Paid : headCostTape head20 ≤ headCostCap 2 0 := by decide +kernel
private theorem head21Paid : headCostTape head21 ≤ headCostCap 2 1 := by decide +kernel
private theorem head30Paid : headCostTape head30 ≤ headCostCap 3 0 := by decide +kernel
private theorem head31Paid : headCostTape head31 ≤ headCostCap 3 1 := by decide +kernel

theorem headTapePaid {chord side : ℕ} (live : chord < 4) (endpoint : side < 2) :
    headCostTape (headWord chord side) ≤ headCostCap chord side := by
  interval_cases chord <;> interval_cases side
  · exact head00Paid
  · exact head01Paid
  · exact head10Paid
  · exact head11Paid
  · exact head20Paid
  · exact head21Paid
  · exact head30Paid
  · exact head31Paid

#print axioms centeredTape_eq
#print axioms headTapePaid

end OppermannP2.FiniteFeeChord.Zero800.Fixed
