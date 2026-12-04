import OppermannP2.HalfJointFirstRow
import LegendreP2.BuchstabTableTree
import LegendreP2.BuchstabSpanTrace

/-! Replay the first row's quoted fee arithmetic. The joint stages separately
certify whether each quote bounds the associated physical charge. -/

namespace OppermannP2.HalfJoint.FirstPrices

open LegendreP2 FiniteSieve BuchstabRead
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open Lean Elab Term Meta

set_option Elab.async false
set_option compiler.relaxedMetaCheck true
set_option maxRecDepth 60000
set_option maxHeartbeats 0

private def feeCount : ℕ := 10744
private def suffixLength : ℕ := 9976

private def readQuotes (filename : String) : TermElabM (Array ℕ) := do
  let some dir := (System.FilePath.mk (← getFileName)).parent
    | throwError "missing source directory"
  let bytes ← IO.FS.readBinFile (dir / ".." / "data" / filename)
  unless bytes.size = 5*feeCount do
    throwError "invalid first joint fee data length"
  return (Array.range feeCount).map fun i => Id.run do
    let mut value := 0
    for j in [:5] do
      value := value ||| (bytes[5*i+j]!.toNat <<< (8*j))
    return value

private def quoteTree (values : Array ℕ) (start size : ℕ) : Lean.Expr := Id.run do
  if hs : size ≤ 16 then
    let mut packed := 0
    for i in [:size] do
      packed := packed ||| (values[start+i]! <<< (SimdWords.width*i))
    return mkApp (mkConst ``Words.leaf) (mkNatLit packed)
  let left := size/2
  return mkApp3 (mkConst ``Words.split) (mkNatLit left)
    (quoteTree values start left) (quoteTree values (start+left) (size-left))
termination_by size
decreasing_by all_goals omega

elab "jointFeeQuotes% " file:str : term => do
  return quoteTree (← readQuotes file.getString) 0 feeCount

def quotes : Words := jointFeeQuotes% "joint-first-fees.bin"

def price (k : ℕ) : ℕ := quotes.cell (k-2048)

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private def pairExpr (p : ℕ×ℕ) : Lean.Expr :=
  mkAppN (mkConst ``Prod.mk [.zero,.zero])
    #[mkConst ``Nat,mkConst ``Nat,mkNatLit p.1,mkNatLit p.2]

private partial def trace (tag : Name) (f : Lean.Expr) (states : Array (ℕ×ℕ)) (a len : ℕ) : TermElabM Lean.Expr := do
  let seed := pairExpr states[a+len]!
  let value := pairExpr states[a]!
  let claim := mkAppN (mkConst ``ScanCert) #[f,mkNatLit a,mkNatLit len,seed,value]
  let proof ← if len ≤ 32 then mkEqRefl value else do
    let left := len/2
    let j := a+left
    let back ← trace tag f states j (len-left)
    let front ← trace tag f states a left
    pure (mkAppN (mkConst ``merge) #[f,mkNatLit a,mkNatLit (len-left),mkNatLit left,
      mkNatLit j,mkNatLit len,seed,pairExpr states[j]!,value,←mkEqRefl (mkNatLit j),
      ←mkEqRefl (mkNatLit len),back,front])
  let name := Name.str tag s!"part{a}_{len}"
  addDecl (.thmDecl {name,type:=claim,value:=proof,levelParams:=[]})
  return mkConst name

elab "jointFeeScan% " input:term "," file:str : term => do
  let functionType ← mkArrow (Lean.mkConst ``Nat) (Lean.mkConst ``Nat)
  let f ← elabTermAndSynthesize input (some functionType)
  let data ← readQuotes file.getString
  let mut tail : ℕ × ℕ := (0,0)
  let mut states := Array.replicate (suffixLength+1) tail
  for j in [:suffixLength] do
    let k := suffixLength-1-j
    let mx := max data[768+k]! tail.1
    tail := (mx, tail.2+Elementary.up mx (2816+k))
    states := states.set! k tail
  trace ((← getCurrNamespace) ++ `jointPriceScan) f states 0 suffixLength

private theorem suffix_checked :
    ScanCert suffixInput 0 suffixLength (0,0) (271040025030,317862629281) :=
  jointFeeScan% suffixInput, "joint-first-fees.bin"

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 101440418785 := by
  decide +kernel

theorem word_of_scan {f : ℕ → ℕ} {result : ℕ×ℕ} {small : ℕ}
    (scan : ScanCert (fun k => f (2816+k)) 0 (12792-2816) (0,0) result)
    (bank : BuchstabTwoCut.smallFee f (SimdReadData.flatBins 16) = small) :
    markWord 16 12792 f =
      small+(result.2+Elementary.up (400000*result.1) ((69*22)^3)) := by
  unfold ScanCert at scan
  rw [scanFrom_zero] at scan
  simp only [markWord, BuchstabTwoCut.highFee, ← SimdReadData.flatBins_eq (k:=16)
    (by decide) (by decide), bank, scan]

theorem word_checked : markWord 16 12792 price = firstMarkCeiling :=
  (word_of_scan suffix_checked small_checked).trans (by decide +kernel)

theorem holdsAt_of_price_budget (theta : Theta4) (root : ThetaRoot) {n marks : ℕ} {cost : ℕ → ℕ}
    (row : InFiniteScore 13000 13128 n)
    (fee : ∀ a, a=n^2 ∨ a=n*(n+1) → ∀ p : ℕ, p.Prime → 2^16 ≤ p →
      (p:ℝ) < Cutpoints.edge 12792 →
      (p:ℝ)*((Grid.Q:ℝ)/width n)*localFee n a p (2^16) 26256 12792/12792 ≤
        cost (smallScore p))
    (checked : markWord 16 12792 cost = marks)
    (positive : marks+squareWords 13000 13128 16 12792 Grid.Q <
      grossWord firstBase 13128 12792) : HoldsAt n := by
  apply holdsAt_of_first_mark_bound row _ positive
  intro a ha
  have inside (m : ℕ) (hm : m ∈ SievePointwise.halfSupport n a ((2^16:ℕ):ℝ)) : 0 < m :=
    (Nat.zero_le a).trans_lt (SievePointwise.mem_halfSupport.mp hm).1.1
  have debit := marked_readout theta root (bits:=16) (Y:=12792) (J:=26256)
    (Q:=Grid.Q) (by decide) (by decide) inside cost (fee a ha)
  rw [checked] at debit
  norm_num only [Nat.cast_pow, Nat.cast_ofNat] at debit ⊢
  exact debit

theorem holdsAt_of_checked_quotes (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 13000 13128 n)
    (fee : ∀ a, a=n^2 ∨ a=n*(n+1) → ∀ p : ℕ, p.Prime → 2^16 ≤ p →
      (p:ℝ) < Cutpoints.edge 12792 →
      (p:ℝ)*((Grid.Q:ℝ)/width n)*localFee n a p (2^16) 26256 12792/12792 ≤
        price (smallScore p)) : HoldsAt n :=
  holdsAt_of_price_budget theta root row fee word_checked first_row_margin.2

#print axioms word_checked
#print axioms holdsAt_of_checked_quotes

end OppermannP2.HalfJoint.FirstPrices
