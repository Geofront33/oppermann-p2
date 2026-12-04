import OppermannP2.Analytic.MobiusMertensReplay
import LegendreP2.ProofNumeral

/-! A packed Mertens prefix with its prime-factor recurrence checked in Lean. -/

namespace OppermannP2.MobiusChebyshev

open LegendreP2.CompletePrimes (bits bits_spec limit)
open Lean Elab Term Meta

set_option Elab.async false
set_option compiler.relaxedMetaCheck true
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

inductive Words where
  | leaf (packed : ℕ)
  | split (pivot : ℕ) (low high : Words)

def Words.read : Words → ℕ → ℕ
  | .leaf packed, i => (packed >>> (16*i)) % 65536
  | .split pivot low high, i => if i<pivot then low.read i else high.read (i-pivot)

private partial def words (data : Array ℕ) (start count : ℕ) : Expr := Id.run do
  if count ≤ 32 then
    let mut packed := 0
    for i in [:count] do
      packed := packed ||| (data[start+i]! <<< (16*i))
    return mkApp (Lean.mkConst ``Words.leaf) (mkNatLit packed)
  let left := count/2
  return mkApp3 (Lean.mkConst ``Words.split) (mkNatLit left)
    (words data start left) (words data (start+left) (count-left))

private def propose (top : ℕ) : Array ℕ × Array ℕ := Id.run do
  let mut factors := #[0,1]
  let mut values := #[32768,32769]
  let mut mobius : Array ℤ := #[0,1]
  let mut current : ℤ := 1
  for n in [2:top+1] do
    let p := n.minFac
    let q := n/p
    let next := if q%p=0 then 0 else -mobius[q]!
    factors := factors.push (if p=n then 0 else p)
    mobius := mobius.push next
    current := current+next
    values := values.push (current+32768).toNat
  return (factors,values)

elab "mertensFactors% " top:num : term => do
  let data := (propose top.getNat).1
  return words data 0 data.size

elab "mertensValues% " top:num : term => do
  let data := (propose top.getNat).2
  return words data 0 data.size

elab "mertensPrimeBits% " count:num : term =>
  pure (LegendreP2.ProofNumeral.encode (bits % 2^count.getNat) 1024)

private partial def verifyBlocks (tag : Name) (arguments : Array Expr) (first count : ℕ) :
    TermElabM Expr := do
  let name := Name.str tag s!"part{first}_{count}"
  let yes := Lean.mkConst ``Bool.true
  let expected ← mkEq (mkAppN (Lean.mkConst ``checkPrefix)
    (arguments ++ #[mkNatLit first,mkNatLit count])) yes
  let proof ← if count ≤ 32 then mkEqRefl yes else do
    let left := count/2
    let right := count-left
    let front ← verifyBlocks tag arguments first left
    let back ← verifyBlocks tag arguments (first+left) right
    pure (mkAppN (Lean.mkConst ``checkPrefix_join)
      (arguments ++ #[mkNatLit first,mkNatLit left,mkNatLit right,front,back]))
  addDecl (.thmDecl {name, type := expected, value := proof, levelParams := []})
  return Lean.mkConst name

elab "mertensPrefix% " prime:term "," values:term "," factors:term "," first:num "," count:num : term => do
  let n := Lean.mkConst ``Nat
  let prime ← elabTermAndSynthesize prime (some (← mkArrow n (Lean.mkConst ``Bool)))
  let values ← elabTermAndSynthesize values (some (← mkArrow n (Lean.mkConst ``Int)))
  let factors ← elabTermAndSynthesize factors (some (← mkArrow n n))
  verifyBlocks ((← getCurrNamespace) ++ `mertensReplay) #[prime,values,factors] first.getNat count.getNat

namespace Pilot

private def primeBits : ℕ := mertensPrimeBits% 4097
private def prime (p : ℕ) : Bool := primeBits.testBit p
private def factors : Words := mertensFactors% 4096
private def factor (n : ℕ) : ℕ :=
  let word := factors.read n
  if word=0 then n else word

def bank : Words := mertensValues% 4096
def values (n : ℕ) : ℤ := (bank.read n : ℤ) - 32768

private theorem prime_checked : bits % 2^4097 = primeBits := by decide +kernel

private theorem prime_valid : ∀ p ≤ 4096, prime p = true → p.Prime := by
  intro p low accepted
  unfold prime at accepted
  simp only [← prime_checked, Nat.testBit_mod_two_pow, show p<4097 by omega, decide_true,
    Bool.true_and] at accepted
  exact (bits_spec (low.trans_lt (by decide : 4096 < limit))).mp accepted

private theorem checked : checkPrefix prime values factor 2 4095 = true :=
  mertensPrefix% prime, values, factor, 2, 4095

theorem mertens_through4096 {n : ℕ} (fit : n ≤ 4096) : values n = mertens n :=
  mertens_readout prime_valid (by decide) (by decide) checked n fit

#print axioms mertens_through4096

end Pilot

end OppermannP2.MobiusChebyshev
