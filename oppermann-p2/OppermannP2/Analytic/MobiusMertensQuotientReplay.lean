import OppermannP2.Analytic.MobiusMertensPilot
import OppermannP2.Analytic.MobiusQuotient
import Batteries.Tactic.OpenPrivate

/-! Check the Mertens recurrence only at the large floor-quotient addresses. -/

namespace OppermannP2.MobiusChebyshev

open Lean Elab Term Meta
open private OppermannP2.MobiusChebyshev.words from OppermannP2.Analytic.MobiusMertensPilot

set_option Elab.async false
set_option compiler.relaxedMetaCheck true
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def quotientRead (n cap : ℕ) (small : ℕ → ℤ) (large : Words) (q : ℕ) : ℤ :=
  if q ≤ cap then small q else (large.read (n/q):ℤ)-32768

private def sumFrom (n : ℕ) (read : ℕ → ℤ) (first : ℕ) (value : ℤ) : ℕ → ℤ
  | 0 => value
  | fuel+1 =>
    if n<first then value else
      let last := quotientEnd n first
      let term := ((last+1-first:ℕ):ℤ)*read (n/first)
      match value+term with
      | .ofNat v => sumFrom n read (last+1) (.ofNat v) fuel
      | .negSucc v => sumFrom n read (last+1) (.negSucc v) fuel

private theorem sumFrom_eq (n : ℕ) (read : ℕ → ℤ) (first : ℕ) (value : ℤ) (fuel : ℕ) :
    sumFrom n read first value fuel = value+quotientSum n read first fuel := by
  induction fuel generalizing first value with
  | zero => simp [sumFrom,quotientSum]
  | succ fuel ih =>
    by_cases done : n<first
    · simp [sumFrom,quotientSum,done]
    · simp only [sumFrom,quotientSum,ite_eq_right done]
      generalize h : value + ((quotientEnd n first+1-first:ℕ):ℤ)*read (n/first) = next
      cases next <;> simp only [ih, ← h, add_assoc]

def checkRecurrences (n : ℕ) (read : ℕ → ℤ) (first count : ℕ) : Bool :=
  (List.range' first count).all fun k =>
    let q := n/k
    decide (read q + sumFrom q read 2 0 q = 1)

theorem checkRecurrences_join {n : ℕ} {read : ℕ → ℤ} {first left right : ℕ}
    (front : checkRecurrences n read first left = true)
    (back : checkRecurrences n read (first+left) right = true) :
    checkRecurrences n read first (left+right) = true := by
  unfold checkRecurrences at *
  rw [← List.range'_append_1,List.all_append,front,back,Bool.true_and]

theorem read_of_checked_recurrences {n cap : ℕ} {small : ℕ → ℤ} {large : Words}
    (low : ∀ q ≤ cap, small q = mertens q)
    (checked : checkRecurrences n (quotientRead n cap small large) 1 (n/(cap+1)) = true) :
    ∀ k, 0<k → quotientRead n cap small large (n/k) = mertens (n/k) := by
  apply mertens_on_quotients (cap:=cap)
  · intro q fit
    simpa only [quotientRead,ite_eq_left fit] using low q fit
  · intro k positive above
    have fit : k ≤ n/(cap+1) := (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr (by
      rw [Nat.mul_comm]
      exact (Nat.le_div_iff_mul_le positive).mp (Nat.succ_le_of_lt above))
    have accepted := of_decide_eq_true (List.all_eq_true.mp checked k (List.mem_range'_1.mpr (by omega)))
    simpa only [sumFrom_eq, zero_add] using accepted

private def proposeQuotients (n cap : ℕ) (small : ℕ → ℤ) : Array ℕ := Id.run do
  let count := n/(cap+1)
  let mut known : Array ℤ := Array.replicate (count+1) 0
  for j in [:count] do
    let k := count-j
    let q := n/k
    let read p := if p≤cap then small p else known[n/p]!
    known := known.set! (n/q) (1-sumFrom q read 2 0 q)
  return known.map fun v => (v+32768).toNat

elab "mertensQuotients% " problem:term "," bound:num "," low:term : term => do
  let nat := Lean.mkConst ``Nat
  let lowerType ← mkArrow nat (Lean.mkConst ``Int)
  let problem ← elabTermAndSynthesize problem (some nat)
  let n ← unsafe evalExpr ℕ nat problem
  let low ← elabTermAndSynthesize low (some lowerType)
  let lowFun ← unsafe evalExpr (ℕ → ℤ) lowerType low
  let proposed := proposeQuotients n bound.getNat lowFun
  return OppermannP2.MobiusChebyshev.words proposed 0 proposed.size

private partial def verifyRecurrences (tag : Name) (arguments : Array Expr)
    (first count : ℕ) : TermElabM Expr := do
  let name := Name.str tag s!"part{first}_{count}"
  let yes := Lean.mkConst ``Bool.true
  let expected ← mkEq (mkAppN (Lean.mkConst ``checkRecurrences)
    (arguments ++ #[mkNatLit first,mkNatLit count])) yes
  let proof ← if count ≤ 1 then mkEqRefl yes else do
    let left := count/2
    let right := count-left
    let front ← verifyRecurrences tag arguments first left
    let back ← verifyRecurrences tag arguments (first+left) right
    pure (mkAppN (Lean.mkConst ``checkRecurrences_join)
      (arguments ++ #[mkNatLit first,mkNatLit left,mkNatLit right,front,back]))
  addDecl (.thmDecl {name, type := expected, value := proof, levelParams := []})
  return Lean.mkConst name

elab "mertensRecurrences% " problem:term "," read:term "," first:num "," count:num : term => do
  let nat := Lean.mkConst ``Nat
  let problem ← elabTermAndSynthesize problem (some nat)
  let readType ← mkArrow nat (Lean.mkConst ``Int)
  let read ← elabTermAndSynthesize read (some readType)
  verifyRecurrences ((← getCurrNamespace) ++ `recurrences) #[problem,read] first.getNat count.getNat

#print axioms read_of_checked_recurrences

end OppermannP2.MobiusChebyshev
