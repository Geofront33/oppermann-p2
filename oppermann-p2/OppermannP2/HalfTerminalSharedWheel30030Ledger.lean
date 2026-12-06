import OppermannP2.HalfTerminalSharedWheel30030Program
import OppermannP2.HalfTerminalSharedWheelInteger

/-! Packed integer certificates for the period-30030 normalized seed. -/

namespace OppermannP2.HalfTerminalSharedWheel.Period30030

open Finset LegendreP2 FiniteSieve Greaves.Wheel
open Lean Elab Term Meta

set_option compiler.relaxedMetaCheck true
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option Elab.async false
set_option exponentiation.threshold 1000000

elab "wheel30030Ledger%" kind:num lane:num : term => do
  let column := lane.getNat
  let family := kind.getNat
  unless family < 2 && column < 2+family do throwError "bad wheel ledger column"
  let some dir := (System.FilePath.mk (← getFileName)).parent | throwError "missing source path"
  let stem := if family=0 then "suffix" else "absolute"
  let count := if family=0 then maxRadius+1 else HalfTerminalQuadratic.terminalHigh+1
  let file := dir/".."/"data"/"research-2026-12-05"/"finite-shared-sieve"/s!"wheel-30030-{stem}.bin"
  let bytes ← IO.FS.readBinFile file
  unless bytes.size=8*count*(2+family) do throwError "wrong radius ledger length"
  let mut word := 0
  for t in [:count] do
    let index := count-1-t
    let mut n := 0
    for j in [:8] do
      n := n ||| (bytes[8*(column*count+index)+j]!.toNat <<< (8*j))
    word := (word <<< 64)+n
  return ProofNumeral.encode word 16384

def suffixLowerWord : ℕ := wheel30030Ledger% 0 0
def suffixUpperWord : ℕ := wheel30030Ledger% 0 1
def absoluteRatioWord : ℕ := wheel30030Ledger% 1 0
def absoluteLowerWord : ℕ := wheel30030Ledger% 1 1
def absoluteUpperWord : ℕ := wheel30030Ledger% 1 2

private def lane (word index : ℕ) : ℕ := (word >>> (64*index)) % 2^64

def suffixLower (j : ℕ) : ℕ := lane suffixLowerWord j
def suffixUpper (j : ℕ) : ℕ := lane suffixUpperWord j
def fixedAddress : ℕ := 28032
def fixedLower : ℕ := 1687162697566
def fixedUpper : ℕ := 1687162697567
def ratio (s : ℕ) : ℕ := if s ≤ fixedAddress then 2 else lane absoluteRatioWord s
def seedLower (s : ℕ) : ℕ := if s ≤ fixedAddress then fixedLower else lane absoluteLowerWord s
def seedUpper (s : ℕ) : ℕ := if s ≤ fixedAddress then fixedUpper else lane absoluteUpperWord s

def suffixCheck (j : ℕ) : Bool :=
  if j < maxRadius then
    checkCell lower upper j j 1 (suffixLower j) (suffixUpper j) &&
      decide (suffixLower j ≤ suffixLower (j+1) ∧ suffixUpper (j+1) ≤ suffixUpper j)
  else checkTail30030 maxRadius 1 (suffixLower maxRadius) (suffixUpper maxRadius)

def addressCheck (s : ℕ) : Bool :=
  let x := ratio s
  let j := Grid.Q/x
  let lo := seedLower s
  let hi := seedUpper s
  decide (0 < x ∧ (s < 28032 ∨ 2^(s-28032) ≤ x^128)) &&
    if maxRadius ≤ j then checkTail30030 Grid.Q x lo hi
    else checkCell lower upper j Grid.Q x lo hi &&
      decide (lo ≤ suffixLower (j+1) ∧ suffixUpper (j+1) ≤ hi)

theorem fixedAddressCheck {s : ℕ} (h : s ≤ fixedAddress) : addressCheck s=true := by
  have exp : 2^(s-28032) ≤ (2:ℕ)^128 := by
    have zero : s-28032=0 := Nat.sub_eq_zero_of_le h
    rw [zero]
    decide
  have far : maxRadius ≤ Grid.Q / 2 := by decide
  have checked : checkTail30030 Grid.Q 2 fixedLower fixedUpper=true := by decide +kernel
  simp only [addressCheck,ratio,seedLower,seedUpper,ite_eq_left h,ite_eq_left far,exp,or_true,checked]
  decide

theorem physical_wheel {result : Wave}
    (cornersChecked : run 0 maxRadius startWave=some result)
    (suffixChecked : ∀ j, 0 < j → j ≤ maxRadius → suffixCheck j=true)
    (addressesChecked : ∀ s ≤ HalfTerminalQuadratic.terminalHigh, addressCheck s=true)
    {n A lo : ℕ} (fit : lo ≤ 33536) (length : (2:ℕ)^lo ≤ (HalfJoint.width n)^128)
    {d s : ℕ} (cell : HalfTerminalQuadratic.TerminalCell lo {2,3,5,7,11,13} d s) :
    HalfJoint.hardMass Grid.Q n A d {2,3,5,7,11,13} ≤ (seedUpper s:ℤ) ∧
      -HalfJoint.hardMass Grid.Q n A d {2,3,5,7,11,13} ≤ -(seedLower s:ℤ) := by
  let P : Finset ℕ := {2,3,5,7,11,13}
  have primes : ∀ p ∈ P, p.Prime := by intro p hp; fin_cases hp <;> decide
  have prod : ∏ p ∈ P, p=period := by decide
  have nodes := corners (le_refl maxRadius) cornersChecked
  have tail : TailCertificate maxRadius (192/1001) 7406 (suffixLower maxRadius)
      (suffixUpper maxRadius) := by
    have endpoint := suffixChecked maxRadius (by decide) le_rfl
    rw [suffixCheck,ite_eq_right (not_lt_of_ge le_rfl)] at endpoint
    simpa only [Nat.cast_one,div_one] using tail30030_of_check endpoint (by decide : 0<1)
  have step (j : ℕ) (j0 : 0 < j) (live : j < maxRadius) :
      CellCertificate lower upper j j (suffixLower j) (suffixUpper j) ∧
      suffixLower j ≤ suffixLower (j+1) ∧ suffixUpper (j+1) ≤ suffixUpper j := by
    have packet := suffixChecked j j0 live.le
    rw [suffixCheck,ite_eq_left live,Bool.and_eq_true] at packet
    have main := cell_of_check packet.1 (by decide : 0<1) (by omega)
    exact ⟨by simpa only [Nat.cast_one,div_one] using main,of_decide_eq_true packet.2⟩
  have suffix := suffix_bounds (W:=period) (cap:=maxRadius) (by decide) (by decide)
    lower upper suffixLower suffixUpper nodes (by norm_num : (0:ℝ) ≤ 7406) residual30030 tail step
  have readRatio (s : ℕ) (h : s ≤ HalfTerminalQuadratic.terminalHigh) :
      0 < ratio s ∧ (s < 28032 ∨ 2^(s-28032) ≤ (ratio s)^128) := by
    have checked := addressesChecked s h
    rw [addressCheck,Bool.and_eq_true] at checked
    exact of_decide_eq_true checked.1
  have envelope (s : ℕ) (h : s ≤ HalfTerminalQuadratic.terminalHigh) {a : ℝ} (a0 : 0 < a)
      (c : ℝ) (size : (Grid.Q:ℝ) ≤ 2*a*ratio s) :
      (seedLower s:ℝ) ≤ normalized period a c ∧ normalized period a c ≤ (seedUpper s:ℝ) := by
    have packet := addressesChecked s h
    rw [addressCheck,Bool.and_eq_true] at packet
    have radiusCheck := packet.2
    have positive := (readRatio s h).1
    let j := Grid.Q/ratio s
    let r := (Grid.Q:ℝ)/ratio s
    change (if maxRadius ≤ j then checkTail30030 Grid.Q (ratio s) (seedLower s) (seedUpper s)
      else checkCell lower upper j Grid.Q (ratio s) (seedLower s) (seedUpper s) &&
        decide (seedLower s ≤ suffixLower (j+1) ∧ suffixUpper (j+1) ≤ seedUpper s)) = true at radiusCheck
    have audit :
        if maxRadius ≤ j then TailCertificate r (192/1001) 7406 (seedLower s) (seedUpper s)
        else CellCertificate lower upper j r (seedLower s) (seedUpper s) ∧
          seedLower s ≤ suffixLower (j+1) ∧ suffixUpper (j+1) ≤ seedUpper s := by
      by_cases far : maxRadius ≤ j
      · rw [ite_eq_left far]
        rw [ite_eq_left far] at radiusCheck
        exact tail30030_of_check radiusCheck positive
      rw [ite_eq_right far]
      rw [ite_eq_right far,Bool.and_eq_true] at radiusCheck
      have room := Nat.lt_mul_div_succ Grid.Q positive
      refine ⟨cell_of_check radiusCheck.1 positive (by simpa [j,Nat.mul_comm] using room.le),?_⟩
      exact of_decide_eq_true radiusCheck.2
    exact at_address (W:=period) (cap:=maxRadius) (by decide) (by decide) positive
      lower upper suffixLower suffixUpper nodes (by norm_num) residual30030 suffix audit a0 c size
  have seed := physical_seed (W:=period) (A:=A) (by decide) P primes prod fit length ratio readRatio
    (fun i => (seedUpper i:ℤ)) (fun i => -(seedLower i:ℤ))
    (fun {_} a0 c i valid h => by
      obtain ⟨lower,upper⟩ := envelope i valid a0 c h
      constructor
      · simpa [normalized] using upper
      · simpa [normalized] using neg_le_neg lower) cell
  simpa using seed

#print axioms physical_wheel

end OppermannP2.HalfTerminalSharedWheel.Period30030

