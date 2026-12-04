module

public import LegendreP2.Certificate
public import Mathlib.Tactic

@[expose] public section

set_option compiler.relaxedMetaCheck true

namespace LegendreP2.FiniteMargins
open Certificate

abbrev SoftRow := ℕ × ℕ × ℕ × ℕ × ℕ

elab "readSoft% " source:term : term => do
  let e ← Lean.Elab.Term.elabTerm source (some (Lean.mkConst ``String))
  let .lit (.strVal s) := e | throwError "expected numerical records"
  let rows ← (s.trimAscii.toString.splitOn "\n").mapM fun line => do
    let [a,b,z,y,k] := line.splitOn " " | throwError "expected five columns"
    let some a := a.toNat? | throwError "invalid left endpoint"
    let some b := b.toNat? | throwError "invalid right endpoint"
    let some z := z.toNat? | throwError "invalid sieve limit"
    let some y := y.toNat? | throwError "invalid mark parameter"
    let some k := k.toNat? | throwError "invalid margin"
    pure ((a,b,z,y,k) : SoftRow)
  return Lean.toExpr rows

def soft : List SoftRow := readSoft% (include_str ".."/".."/"greaves_soft.rows")
def softRows : List Row := soft.map (fun (a,b,_,_,k) => (a,b,k))
def joint : List Row := readRows% (include_str ".."/".."/"joint_sieve.rows")
def johnston : List Row := readRows% (include_str ".."/".."/"joint_sieve_johnston.rows")
def compensated : List Row := readRows% (include_str ".."/".."/"compensated_sieve.rows")

def width (a : ℕ) :=
  if a < 17408 then 64 else if a < 19008 then 32 else if a < 19744 then 16
    else if a < 20000 then 8 else if a < 20480 then 16 else 8

set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

theorem soft_table : valid 20864 59368034 15744 softRows = true ∧ soft.length = 232 ∧
    soft.all (fun (a,b,z,y,_) => b == a+width a &&
      (z,y) == (if a < 20000 then (20,502) else (19,500))) = true := by decide +kernel
theorem joint_table : valid 25600 178670028 20736 joint = true ∧ joint.length = 122 := by decide +kernel
theorem johnston_table : valid 26784 3030963 25600 johnston = true ∧ johnston.length = 184 := by decide +kernel
theorem compensated_table : valid 28160 20022915 26784 compensated = true ∧ compensated.length = 84 := by decide +kernel
theorem minima : (20856,20864,59368034) ∈ softRows ∧ (25584,25600,178670028) ∈ joint ∧
    (26432,26440,3030963) ∈ johnston ∧ (28048,28064,20022915) ∈ compensated := by decide +kernel

/-- The printed tables provide an applicable record at each score in the
    combined span. The soft and joint tables overlap at their interface. -/
theorem covers_score {x : ℝ} (hl : 15744 ≤ x) (hh : x < 33552) :
    ∃ a b k : ℕ, a ≤ x ∧ x < b ∧ 3030963 ≤ k ∧
      ((a,b,k) ∈ softRows ∨ (a,b,k) ∈ joint ∨ (a,b,k) ∈ johnston ∨
        (a,b,k) ∈ compensated ∨ (a,b,k) ∈ finiteRows) := by
  by_cases h1 : x < 20864
  · obtain ⟨a,b,k,mem,lo,hi,hk⟩ := covers soft_table.1 x hl h1
    exact ⟨a,b,k,lo,hi,by omega,Or.inl mem⟩
  by_cases h2 : x < 25600
  · obtain ⟨a,b,k,mem,lo,hi,hk⟩ := covers joint_table.1 x (by push_cast; linarith) h2
    exact ⟨a,b,k,lo,hi,by omega,Or.inr (Or.inl mem)⟩
  by_cases h3 : x < 26784
  · obtain ⟨a,b,k,mem,lo,hi,hk⟩ := covers johnston_table.1 x (by push_cast; linarith) h3
    exact ⟨a,b,k,lo,hi,hk,Or.inr (Or.inr (Or.inl mem))⟩
  by_cases h4 : x < 28160
  · obtain ⟨a,b,k,mem,lo,hi,hk⟩ := covers compensated_table.1 x (by push_cast; linarith) h4
    exact ⟨a,b,k,lo,hi,by omega,Or.inr (Or.inr (Or.inr (Or.inl mem)))⟩
  obtain ⟨a,b,k,mem,lo,hi,hk⟩ := covers finite_table x (by push_cast; linarith) hh
  exact ⟨a,b,k,lo,hi,by omega,Or.inr (Or.inr (Or.inr (Or.inr mem)))⟩

end LegendreP2.FiniteMargins
