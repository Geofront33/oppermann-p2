import OppermannP2.HalfTerminalQuadraticCenteredCost
import Lean

/-! Kernel replay of the centered debit in bounded pieces. -/

namespace OppermannP2.HalfTerminalQuadratic

open Finset

def centeredTerm (K : ℕ) (fee : ℕ → ℕ) (i : ℕ) : ℕ :=
  let word := fun j => if j<K then fee (3200+j) else 0
  centeredFee (3200+i) (word i) (word (i+1))

def centeredPart (K : ℕ) (fee : ℕ → ℕ) (start length : ℕ) : ℕ :=
  ((List.range' start length).map (centeredTerm K fee)).sum

theorem centeredPart_join {K start left right total a b : ℕ} {fee : ℕ → ℕ}
    (length : left+right=total)
    (earlier : centeredPart K fee start left=a)
    (later : centeredPart K fee (start+left) right=b) :
    centeredPart K fee start total=a+b := by
  unfold centeredPart at *
  rw [←length, ←List.range'_append_1, List.map_append, List.sum_append, earlier, later]

theorem centeredSuffix_eq_part (K : ℕ) (fee : ℕ → ℕ) :
    centeredSuffix K fee=centeredPart K fee 0 K := by
  unfold centeredSuffix centeredPart centeredTerm
  have interval : Ico 0 K=range K := by
    ext i
    simp
  rw [←List.sum_toFinset _ List.nodup_range', List.toFinset_range'_1, Nat.zero_add, interval]

open Lean Meta Elab Term in
private partial def assemble (name : Name) (K : Nat) (fee : Lean.Expr)
    (parts : Array Nat) (start first past : Nat) : TermElabM (Lean.Expr × Nat) := do
  let a := first*128
  let b := min K (past*128)
  let len := b-a
  let target := mkAppN (mkConst ``centeredPart) #[mkNatLit K,fee,mkNatLit a,mkNatLit len]
  let (sum, proof) ← if past=first+1 then
    let value := parts[first]!
    pure (value, ←mkEqRefl (mkNatLit value))
  else
    let mid := (first+past)/2
    let left := mid*128-a
    let right := b-mid*128
    let (earlier, x) ← assemble name K fee parts start first mid
    let (later, y) ← assemble name K fee parts start mid past
    let proof := mkAppN (mkConst ``centeredPart_join)
      #[mkNatLit K,mkNatLit a,mkNatLit left,mkNatLit right,mkNatLit len,mkNatLit x,mkNatLit y,
        fee,←mkEqRefl (mkNatLit len),earlier,later]
    pure (x+y,proof)
  let declaration := name ++ Name.mkSimple s!"part{start}_{first}_{past}"
  let type ← mkEq target (mkNatLit sum)
  addDecl (.thmDecl {name:=declaration,levelParams:=[],type,value:=proof})
  return (mkConst declaration,sum)

open Lean Meta Elab Term in
elab "centeredSuffixReplay%" key:num "," size:num "," fee:term "," path:str : term => do
  let K := size.getNat
  let n := (K+127)/128
  let lines := (← IO.FS.readFile path.getString).trimAscii.toString.splitOn "\n"
  let some proposed := (lines.map fun item => item.trimAscii.toString.toNat?).toArray.mapM id
    | throwError "expected a list of decimal chunk sums"
  unless n>0 && proposed.size=n do
    throwError "centered suffix needs {n} chunk sums"
  let fee ← elabTermAndSynthesize fee (some (←mkArrow (mkConst ``Nat) (mkConst ``Nat)))
  let (proof, total) ← assemble ((←getCurrNamespace) ++ `centeredReplay) K fee proposed key.getNat 0 n
  let start := mkApp2 (mkConst ``centeredSuffix) (mkNatLit K) fee
  let middle := mkAppN (mkConst ``centeredPart) #[mkNatLit K,fee,mkNatLit 0,mkNatLit K]
  return mkAppN (mkConst ``Eq.trans [.succ .zero])
    #[mkConst ``Nat,start,middle,mkNatLit total,
      mkApp2 (mkConst ``centeredSuffix_eq_part) (mkNatLit K) fee,proof]

end OppermannP2.HalfTerminalQuadratic
