import OppermannP2.HalfTerminalFiveCenteredCost
import OppermannP2.HalfTerminalBankReplay
import Lean

namespace OppermannP2.HalfTerminalFive.UniformCost

open Lean Elab Term Finset LegendreP2
open LegendreP2.Elementary (up)
open LegendreP2.FiniteSieve.SimdWords (digit)
open HalfTerminalQuadratic

set_option Elab.async false
set_option maxRecDepth 22000
set_option maxHeartbeats 1000000

/-- Split the fee lanes into short blocks so each price reads a short word. -/
inductive FeeTape
  | words (packed : ℕ)
  | split (length : ℕ) (left right : FeeTape)

def FeeTape.get : FeeTape → ℕ → ℕ
  | .words packed, i => digit packed i
  | .split length left right, i =>
    if i < length then left.get i else right.get (i-length)

def FeeTape.fee (tape : FeeTape) (k : ℕ) : ℕ := tape.get (k-1664)

private def loadWord (data : ByteArray) (i : ℕ) : ℕ :=
  (List.range 8).foldl (fun value j => value + ((data.get! (8*i+j)).toNat <<< (8*j))) 0

private partial def feeTapeExpr (raw : ByteArray) (first count : Nat) : TermElabM Expr := do
  if count ≤ 64 then
    let mut block := 0
    for j in [:count] do
      let w := loadWord raw (first+j)
      unless w < 2^40 do throwError "uniform five-column fee is wider than a tape digit"
      block := block + (w <<< (160*j))
    return mkApp (mkConst ``FeeTape.words) (mkRawNatLit block)
  else
    let left := max 64 (64*(count/128))
    let a ← feeTapeExpr raw first left
    let b ← feeTapeExpr raw (first+left) (count-left)
    return mkApp3 (mkConst ``FeeTape.split) (mkNatLit left) a b

elab "uniformFeeRange%" file:str first:num count:num : term => do
  let raw ← IO.FS.readBinFile file.getString
  unless 8 * (first.getNat + count.getNat) ≤ raw.size do
    throwError "five-column fee slice is out of bounds"
  feeTapeExpr raw first.getNat count.getNat

def fastFee (k current next : ℕ) : ℕ :=
  up (current*(2*k+1)) (2*k*(k+1)) +
    up ((current-next)*66000000) centeredPrecision +
    up (next-current) 12001

private theorem log_ratio (k : ℕ) (hk : 2 ≤ k) :
    incNumerator k * (2*k*(k+1)) ≤ (2*k+1) * incDenominator k := by
  unfold incNumerator incDenominator
  have fits : 3*k ≤ 6*k*k := by nlinarith
  zify [fits]
  ring_nf
  nlinarith only [mul_nonneg (show (0:ℤ) ≤ (k:ℤ)-2 by omega) (show 0 ≤ (k:ℤ) by positivity)]

private theorem up_div_compare {a b c d : ℕ} (hb : 0 < b) (hd : 0 < d)
    (cross : a*d ≤ c*b) : up a b ≤ up c d := by
  have next : c ≤ up c d * d := by
    simpa only [Nat.mul_comm] using
      ((ceilDiv_le_iff_le_mul hd).mp (show up c d ≤ up c d from le_rfl))
  have abs : a*d ≤ (up c d*b)*d := by
    calc
      a*d ≤ c*b := cross
      _ ≤ (up c d*d)*b := Nat.mul_le_mul_right b next
      _ = (up c d*b)*d := by ac_rfl
  apply (ceilDiv_le_iff_le_mul hb).mpr
  simpa only [Nat.mul_comm] using Nat.le_of_mul_le_mul_right abs hd

theorem fee_bound (k current next : ℕ) (active : 3200 ≤ k) :
    centeredFee k current next ≤ fastFee k current next := by
  have huNext : centeredUpperTicks (k+1) ≤ 66000000 := by
    unfold centeredUpperTicks
    split_ifs
    · decide
    · exact min_le_left _ _
  have inc : up (current*incNumerator k) (incDenominator k) ≤
      up (current*(2*k+1)) (2*k*(k+1)) := by
    apply up_div_compare (by unfold incDenominator; positivity) (by positivity)
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left current (log_ratio k (by omega))
  have drift : up ((current-next)*centeredUpperTicks (k+1)) centeredPrecision ≤
      up ((current-next)*66000000) centeredPrecision := by
    apply (ceilDiv_le_iff_le_mul (by decide : 0 < centeredPrecision)).mpr
    exact (Nat.mul_le_mul_left _ huNext).trans
      ((ceilDiv_le_iff_le_mul (by decide : 0 < centeredPrecision)).mp le_rfl)
  exact Nat.add_le_add_right (Nat.add_le_add inc drift) _

def fastSuffix (length : ℕ) (fee : ℕ → ℕ) : ℕ :=
  let word := fun i => if i < length then fee (3200+i) else 0
  ∑ i ∈ range length, fastFee (3200+i) (word i) (word (i+1))

theorem suffix_bound (length : ℕ) (fee : ℕ → ℕ) :
    centeredSuffix length fee ≤ fastSuffix length fee := by
  unfold centeredSuffix fastSuffix
  exact sum_le_sum fun i _ => fee_bound _ _ _ (by omega)

theorem debit_bound {height lower middle upper : ℕ} {fee : ℕ → ℕ}
    (low : lowWord (fun k => if k < 1664 then 0 else fee k) = lower)
    (mid : middleWord fee = middle)
    (high : fastSuffix (height-3200) fee = upper) :
    centeredDebit height fee ≤ lower + middle + upper := by
  unfold centeredDebit centeredDebitFrom
  rw [low,mid,←high]
  exact Nat.add_le_add_left (suffix_bound _ _) _

def fastTerm (length : ℕ) (fee : ℕ → ℕ) (i : ℕ) : ℕ :=
  let word := fun j => if j < length then fee (3200+j) else 0
  fastFee (3200+i) (word i) (word (i+1))

def fastPart (length : ℕ) (fee : ℕ → ℕ) (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fastTerm length fee)).sum

theorem fastPart_join {K start left right total a b : ℕ} {fee : ℕ → ℕ}
    (length : left+right=total)
    (earlier : fastPart K fee start left=a)
    (later : fastPart K fee (start+left) right=b) : fastPart K fee start total=a+b := by
  unfold fastPart at *
  rw [←length, ←List.range'_append_1, List.map_append, List.sum_append, earlier, later]

theorem fastSuffix_eq_part (K : ℕ) (fee : ℕ → ℕ) :
    fastSuffix K fee=fastPart K fee 0 K := by
  unfold fastSuffix fastPart fastTerm
  have interval : Ico 0 K=range K := by ext i; simp
  rw [←List.sum_toFinset _ List.nodup_range', List.toFinset_range'_1, Nat.zero_add, interval]

open Lean Meta in
private partial def replay (name : Name) (K : Nat) (fee : Expr) (parts : Array Nat)
    (first past : Nat) : TermElabM (Expr × Nat) := do
  let start := first*256
  let finish := min K (past*256)
  let len := finish-start
  let type := mkAppN (mkConst ``fastPart) #[mkNatLit K,fee,mkNatLit start,mkNatLit len]
  let (sum, proof) ← if past=first+1 then
    let value := parts[first]!
    pure (value, ←mkEqRefl (mkNatLit value))
  else
    let mid := (first+past)/2
    let left := mid*256-start
    let right := finish-mid*256
    let (earlier, x) ← replay name K fee parts first mid
    let (later, y) ← replay name K fee parts mid past
    let proof := mkAppN (mkConst ``fastPart_join)
      #[mkNatLit K,mkNatLit start,mkNatLit left,mkNatLit right,mkNatLit len,mkNatLit x,mkNatLit y,
        fee,←mkEqRefl (mkNatLit len),earlier,later]
    pure (x+y,proof)
  let declaration := Name.str name s!"blocks{first}_{past}"
  let type ← mkEq type (mkNatLit sum)
  addDecl (.thmDecl {name:=declaration,levelParams:=[],type,value:=proof})
  return (mkConst declaration,sum)

open Lean Meta in
elab "uniformFastSuffix%" size:num "," fee:term "," path:str "," index:num : term => do
  let K := size.getNat
  let lines := (← IO.FS.readFile path.getString).trimAscii.toString.splitOn "\n"
  let some line := lines[index.getNat]? | throwError "missing suffix row"
  let some proposed := (line.splitOn " ").toArray.mapM String.toNat?
    | throwError "expected a list of decimal chunk sums"
  unless K>0 && proposed.size=(K+255)/256 do throwError "incorrect suffix chunk count"
  let fee ← elabTermAndSynthesize fee (some (←mkArrow (mkConst ``Nat) (mkConst ``Nat)))
  let name ← mkFreshUserName `fastSuffixBlocks
  let (proof, total) ← replay name K fee proposed 0 proposed.size
  let start := mkApp2 (mkConst ``fastSuffix) (mkNatLit K) fee
  let middle := mkAppN (mkConst ``fastPart) #[mkNatLit K,fee,mkNatLit 0,mkNatLit K]
  return mkAppN (mkConst ``Eq.trans [.succ .zero])
    #[mkConst ``Nat,start,middle,mkNatLit total,
      mkApp2 (mkConst ``fastSuffix_eq_part) (mkNatLit K) fee,proof]

open Lean Meta in
elab "uniformReceiptSum%" sum:num : term <= expected => do
  let type ← instantiateMVars expected
  let name ← mkFreshUserName `uniformReceiptSum
  addDecl (.thmDecl {name,levelParams:=[],type,value:=←mkEqRefl (mkNatLit sum.getNat)})
  return mkConst name

#print axioms debit_bound

end OppermannP2.HalfTerminalFive.UniformCost
