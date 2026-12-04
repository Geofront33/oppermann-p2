module

public import LegendreP2.DirectCoefficients

@[expose] public section

set_option compiler.relaxedMetaCheck true

namespace LegendreP2.DirectGrid
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def grid : ℕ := 64
def unit : ℕ := 2^84
def cap (n : ℕ) := (n+2)*grid
def firstCell (n : ℕ) := if n%2=0 then 2*grid else grid
def child (n i : ℕ) := (if n%2=0 then i else max (3*grid) i)-grid

/-- Fixed-width packing keeps each kernel lookup on short arrays. -/
private def pack (a : Array ℕ) : Array ℕ := Id.run do
  let mut out := #[]
  for block in [:(a.size+63)/64] do
    let mut word := 0
    for j in [:64] do
      word := word + (a[64*block+j]?.getD 0 <<< (96*j))
    out := out.push word
  return out

def getPacked (a : Array ℕ) (i : ℕ) : ℕ :=
  (a[i/64]?.getD 0 >>> (96*(i%64))) % 2^96

/- Generate candidate suffix sums. The soundness lemmas below check the
rounded integer inequalities directly in the kernel. -/
open Lean Elab Term in
elab "directRows%" : term => do
  let mut rows : Array (Array Nat) := #[#[]]
  for n in [1:21] do
    let size := cap n
    let mut a := Array.replicate size 0
    let mut total := 0
    for j in [:size] do
      let i := size-1-j
      let prev := if n=1 then (3*grid-i)*unit else (rows[n-1]?.getD #[])[child n i]?.getD 0
      if firstCell n ≤ i then total := total+(prev+i-1)/i
      a := a.set! i total
    rows := rows.push a
  return toExpr (rows.map pack)

def suffixData : Array (Array ℕ) := directRows%

/-- Suffix beginning with cell i. The table vanishes at the analytic support endpoint. -/
def suffix (n i : ℕ) := if i<cap n then getPacked (suffixData[n]?.getD #[]) i else 0
def height (n i : ℕ) := suffix n i-suffix n (i+1)

open Lean Elab Term in
elab "directExp%" : term => do
  let mut a := #[unit]
  for j in [:22*grid] do a := a.push (63*a[j]!/64)
  return toExpr (pack a)

def expLow (j : ℕ) := getPacked (directExp% : Array ℕ) j

private def checks (n i : ℕ) : Bool :=
  let u := if n=1 then (3*grid-i)*unit else suffix (n-1) (child n i)
  decide (suffix n i=height n i+suffix n (i+1) ∧
    (firstCell n ≤ i → u ≤ i*height n i) ∧
    10^8*height n i*max (3*grid) (i+1) ≤ 
      2*coeffNum n*(3*grid)*expLow (i+1-2*grid))

private theorem checked : ∀ n : Fin 20, (List.range (cap (n.val+1))).all (checks (n.val+1)) = true := by
  decide +kernel

theorem numeric {n i : ℕ} (hn : 1 ≤ n) (ht : n ≤ 20) (hi : i<cap n) :
    suffix n i=height n i+suffix n (i+1) ∧
    (firstCell n ≤ i → (if n=1 then (3*grid-i)*unit else suffix (n-1) (child n i)) ≤ i*height n i) ∧
    10^8*height n i*max (3*grid) (i+1) ≤ 2*coeffNum n*(3*grid)*expLow (i+1-2*grid) := by
  have h := checked ⟨n-1,by omega⟩
  simp only [show n-1+1=n by omega] at h
  exact of_decide_eq_true (List.all_eq_true.mp h i (List.mem_range.mpr hi))

private theorem exp_checked : expLow 0=unit ∧ (List.range (22*grid)).all
    (fun j => decide (64*expLow (j+1) ≤ 63*expLow j))=true := by decide +kernel

theorem exp_zero : expLow 0=unit := exp_checked.1

theorem exp_step (j : ℕ) (hj : j<22*grid) : 64*expLow (j+1) ≤ 63*expLow j :=
  of_decide_eq_true (List.all_eq_true.mp exp_checked.2 j (List.mem_range.mpr hj))

end LegendreP2.DirectGrid
