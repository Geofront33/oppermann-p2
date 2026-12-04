module

public import LegendreP2.DyadicQuarterData
public import LegendreP2.DyadicMarkParameters

@[expose] public section

set_option compiler.relaxedMetaCheck true

namespace LegendreP2.DyadicBlockMachine.Fine.Quarter.Candidates
open Finset BlockSieve DoubleMark

elab "markWitnesses% " source:term : term => do
  let e ← Lean.Elab.Term.elabTerm source (some (Lean.mkConst ``String))
  let .lit (.strVal input) := e | throwError "expected a marked-prime certificate"
  let rows := input.trimAscii.toString.splitOn "\n"
  unless rows.length == 4*183 do throwError "expected four rows of 183 marked-prime bins"
  let mut values : Array (ℕ×ℕ) := #[]
  for (line, index) in rows.zipIdx do
    let [some a,some i,some level,some fee] := (line.splitOn " ").map String.toNat?
      | throwError "invalid marked-prime witness at {index}"
    unless a == 2096+index/183 && i == 53+index%183 && level > 0 do
      throwError "misplaced marked-prime witness at {index}"
    values := values.push (level,fee)
  pure (Lean.toExpr values)

def witnesses : Array (ℕ×ℕ) := markWitnesses% (include_str ".."/"dyadic-data"/"marks-2096-2100.rows")

def entry (a i : ℕ) := witnesses[(a-2096)*183+(i-53)]?.getD (0,0)
def fee (a i : ℕ) := (entry a i).2
def budget (a : ℕ) := ∑i∈Ico 53 236, fee a i

def balance (a : ℕ) : ℤ :=
  ((baseValue a*Dyadic.L a (a+1)/Dyadic.Q:ℕ):ℤ)-((budget a+tailValue a:ℕ):ℤ)
    -(Dyadic.D a:ℤ)+(refundValue a:ℤ)

def margin : ℕ→ℕ
  | 2096 => 2087664479
  | 2097 => 1867415993
  | 2098 => 1574067047
  | 2099 => 1270416089
  | _ => 0

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem arithmetic {a : ℕ} (lo : 2096≤a) (hi : a≤2099) :
    0<margin a ∧ balance a=margin a := by
  interval_cases a <;> decide +kernel

/-- Four row conclusions with the actual base, refunds and final marks,
conditional only on the first 183 marked-prime fees and the stated prime estimates. -/
theorem square_of_front {C : ℝ} (hd : Cutpoints.Dusart56 C) (theta : DyadicPrimeMass.Theta4)
    {n a : ℕ} (hn : 0<n) (start : 2096≤a) (stop : a≤2099)
    (lo : (a:ℝ)≤score (n^2+2*n)) (hi : score (n^2+2*n)<(a+1:ℕ))
    (front : Front n (fee a)) : InSquare n := by
  have ar:=arithmetic start stop
  have row:=row_of_front hd theta hn start stop lo (four_rows start stop) (fee a) front
    (le_refl (budget a)) ar.2.ge
  apply Dyadic.inSquare_of_positive_estimates hn _ lo hi ar.1 row
  interval_cases a <;> decide +kernel

end LegendreP2.DyadicBlockMachine.Fine.Quarter.Candidates
