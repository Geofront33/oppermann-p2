import OppermannP2.HalfJointImplicitCenteredGrouping
import OppermannP2.HalfTerminalCenteredReplay

/-! Replay the centered debit using one fee for each four consecutive scores. -/

namespace OppermannP2.HalfTerminalQuadratic

open LegendreP2.Elementary (up)
open Lean Meta Elab Term

set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 600000

private def increment (k price : ℕ) : ℕ :=
  up (price * incNumerator k) (incDenominator k)

def centeredQuartetPart (blocks : ℕ) (fees : ℕ → ℕ) (first count : ℕ) : ℕ :=
  CenteredQuartets.fourPart centeredFee increment blocks fees first count

theorem centeredQuartetPart_join {blocks first left right count a b : ℕ} {fees : ℕ → ℕ}
    (length : left+right=count)
    (before : centeredQuartetPart blocks fees first left=a)
    (following : centeredQuartetPart blocks fees (first+left) right=b) :
    centeredQuartetPart blocks fees first count=a+b := by
  unfold centeredQuartetPart CenteredQuartets.fourPart at *
  rw [←length,←List.range'_append_1,List.map_append,List.sum_append,before,following]

private theorem fee_diagonal (k p : ℕ) : centeredFee k p p = increment k p := by
  simp only [centeredFee,increment,Nat.sub_self,Nat.zero_mul,
    show up 0 centeredPrecision=0 by decide,show up 0 12001=0 by decide,Nat.add_zero]

theorem centeredSuffix_eq_quartets (blocks : ℕ) (fees : ℕ → ℕ) :
    centeredSuffix (4*blocks) (fun k => fees (k/4)) = centeredQuartetPart blocks fees 0 blocks := by
  rw [centeredSuffix_eq_part]
  exact CenteredQuartets.scorePart_eq_fourPart fee_diagonal fees (by omega : 0+blocks≤blocks)

private partial def replayQuartets (tag : Name) (blocks : Nat) (fees : Expr)
    (parts : Array Nat) (first past : Nat) : TermElabM (Expr × Nat) := do
  let a := 32*first
  let b := min blocks (32*past)
  let count := b-a
  let (proof, total) ← if past=first+1 then
    let value := parts[first]!
    pure (←mkEqRefl (mkNatLit value),value)
  else
    let mid := (first+past)/2
    let left := 32*mid-a
    let right := b-32*mid
    let (before, x) ← replayQuartets tag blocks fees parts first mid
    let (following, y) ← replayQuartets tag blocks fees parts mid past
    pure (mkAppN (Lean.mkConst ``centeredQuartetPart_join)
      #[mkNatLit blocks,mkNatLit a,mkNatLit left,mkNatLit right,mkNatLit count,
        mkNatLit x,mkNatLit y,fees,←mkEqRefl (mkNatLit count),before,following],x+y)
  let name := Name.str tag s!"part{first}_{past}"
  let type ← mkEq (mkAppN (Lean.mkConst ``centeredQuartetPart)
    #[mkNatLit blocks,fees,mkNatLit a,mkNatLit count]) (mkNatLit total)
  addDecl (.thmDecl {name,type,value:=proof,levelParams:=[]})
  return (Lean.mkConst name,total)

elab "centeredQuartetReplay%" blocks:num "," fees:term "," path:str : term => do
  let n := blocks.getNat
  let lines := (← IO.FS.readFile path.getString).trimAscii.toString.splitOn "\n"
  let some parts := (lines.map fun item => item.trimAscii.toString.toNat?).toArray.mapM id
    | throwError "expected a list of decimal chunk sums"
  unless n>0 && parts.size=(n+31)/32 do
    throwError "centered quartets need {(n+31)/32} chunk sums"
  let fees ← elabTermAndSynthesize fees (some (←mkArrow (Lean.mkConst ``Nat) (Lean.mkConst ``Nat)))
  let name := Name.str (←getCurrNamespace) "centeredQuartets"
  return (←replayQuartets name n fees parts 0 parts.size).1

#print axioms centeredSuffix_eq_quartets

end OppermannP2.HalfTerminalQuadratic
