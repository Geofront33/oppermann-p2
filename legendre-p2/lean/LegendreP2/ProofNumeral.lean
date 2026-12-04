module
public import Lean
public meta import Lean

@[expose] public section
namespace LegendreP2.ProofNumeral

/-- Kernel reduction assembles two adjacent limbs. -/
@[noinline] def join (shift high low : Nat) : Nat := (high <<< shift) + low

open Lean in
/-- Store a large leaf with a varying low word for literal hashing.
The kernel discards this fingerprint by shifting right by 64. -/
def fingerprintedLeaf (n : Nat) : Expr :=
  if n < 2^64 then mkRawNatLit n
  else mkApp2 (mkConst ``Nat.shiftRight)
    (mkRawNatLit ((n <<< 64) ||| (n % 18446744073709551557))) (mkRawNatLit 64)

open Lean in
/-- Binary tree with at most limbBits payload bits per leaf. Splits are aligned
to limbs, and an entirely zero range needs only one literal. -/
def encodeWith (n limbBits : Nat) (leaf : Nat → Expr) : Expr := Id.run do
  let width := max 1 limbBits
  if n.log2 < width then return leaf n
  let rec build (n : Nat) : Nat → Expr
    | 0 => leaf n
    | sz+1 =>
      if n = 0 then leaf 0
      else
        let shift := width <<< sz
        let lo := n % (1 <<< shift)
        let hi := n >>> shift
        if hi = 0 then build lo sz
        else if lo = 0 then mkApp2 (mkConst ``Nat.shiftLeft) (build hi sz) (mkRawNatLit shift)
        else mkApp3 (mkConst ``join) (mkRawNatLit shift) (build hi sz) (build lo sz)
  return build n ((n.log2/width).log2+1)

open Lean in
def encode (n : Nat) (limbBits : Nat := 256) : Expr := encodeWith n limbBits mkRawNatLit

open Lean in
/-- Decode a literal or a tree built by `encode` without a kernel reduction. -/
partial def read? (e : Expr) : Option Nat := do
  let e := e.consumeMData
  if let some n := e.rawNatLit? then return n
  let args := e.getAppArgs
  if e.isAppOfArity ``OfNat.ofNat 3 && args[0]!.isConstOf ``Nat then
    return ← read? args[1]!
  if e.isAppOfArity ``join 3 then
    let s ← args[0]!.rawNatLit?
    let h ← read? args[1]!
    let l ← read? args[2]!
    return (h <<< s) + l
  if e.isAppOfArity ``Nat.shiftRight 2 then
    let n ← args[0]!.rawNatLit?
    let s ← args[1]!.rawNatLit?
    return n >>> s
  if e.isAppOfArity ``Nat.shiftLeft 2 then
    let h ← read? args[0]!
    let s ← args[1]!.rawNatLit?
    return h <<< s
  none

open Lean Meta in
/-- Read named values and projections as well as the explicit tree. -/
def decode? (e : Expr) : MetaM (Option Nat) := do
  if let some n := read? e then return some n
  return read? (← withTransparency .all (whnf e))

end LegendreP2.ProofNumeral
