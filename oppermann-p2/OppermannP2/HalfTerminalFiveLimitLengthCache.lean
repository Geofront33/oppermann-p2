import OppermannP2.HalfTerminalFiveSharedLimitCheck
import LegendreP2.ProofNumeral

/-! Cache the sizes of subtrees without storing the numerical ceilings twice. -/

namespace OppermannP2.HalfTerminalFive

open Lean Elab Term

inductive CeilingLengthTree
  | leaf (size : ℕ)
  | fork (size leftSize : ℕ) (left right : CeilingLengthTree)

def CeilingLengthTree.size : CeilingLengthTree → ℕ
  | .leaf size | .fork size _ _ _ => size

def CeilingLane.lengthTree : CeilingLane → CeilingLengthTree
  | .broad count | .data count _ => .leaf count
  | .join left right =>
    .fork (left.size+right.size) left.size left.lengthTree right.lengthTree

theorem CeilingLane.lengthTree_size (lane : CeilingLane) :
    lane.lengthTree.size=lane.size := by
  cases lane <;> rfl

def CeilingLane.fastGet : CeilingLane → CeilingLengthTree → ℕ → ℕ
  | .join left right, .fork _ leftSize lhs rhs, i =>
    if i<leftSize then left.fastGet lhs i else right.fastGet rhs (i-leftSize)
  | lane, _, i => lane.get i

theorem CeilingLane.fastGet_eq (lane : CeilingLane) (i : ℕ) :
    lane.fastGet lane.lengthTree i=lane.get i := by
  induction lane generalizing i with
  | broad _ | data _ _ => rfl
  | join left right ihLeft ihRight =>
    simp only [CeilingLane.fastGet,CeilingLane.lengthTree,CeilingLane.get,ihLeft,ihRight]

structure CeilingStageLengths where
  narrow : CeilingLengthTree
  wide : CeilingLengthTree

def CeilingStage.lengthTree (stage : CeilingStage) : CeilingStageLengths :=
  ⟨stage.narrow.lengthTree,stage.wide.lengthTree⟩

def CeilingStageLengths.lane (stage : CeilingStageLengths) (span : ℕ) : CeilingLengthTree :=
  if span=4 then stage.narrow else stage.wide

theorem CeilingStageLengths.lane_eq (stage : CeilingStage) (span : ℕ) :
    stage.lengthTree.lane span=(stage.lane span).lengthTree := by
  by_cases narrow : span=4 <;> simp [CeilingStage.lengthTree,CeilingStageLengths.lane,CeilingStage.lane,narrow]

inductive CeilingBankLengths
  | leaf (stage : CeilingStageLengths)
  | join (size : ℕ) (left right : CeilingBankLengths)

def CeilingBank.lengthTree : CeilingBank → CeilingBankLengths
  | .leaf stage => .leaf stage.lengthTree
  | .join count left right => .join count left.lengthTree right.lengthTree

def CeilingBankLengths.get : CeilingBankLengths → ℕ → CeilingStageLengths
  | .leaf stage, _ => stage
  | .join size left right, i => if i<size then left.get i else right.get (i-size)

theorem CeilingBank.lengthTree_get (bank : CeilingBank) (stage : ℕ) :
    bank.lengthTree.get stage=(bank.get stage).lengthTree := by
  induction bank generalizing stage with
  | leaf q => rfl
  | join count left right ihLeft ihRight =>
    simp only [CeilingBankLengths.get,CeilingBank.lengthTree,CeilingBank.get]
    split_ifs <;> simp only [ihLeft,ihRight]

def sharedLimitCheckCached (bank : CeilingBank) (cache : CeilingBankLengths) (span offset : ℕ)
    (stages ceiling : ℕ → ℕ) (first count : ℕ) : Bool :=
  (List.range' first count).all fun j =>
    let lane := (bank.get (stages j)).lane span
    let lengths := (cache.get (stages j)).lane span
    decide (offset+j<lengths.size ∧ lane.fastGet lengths (offset+j)≤ceiling j)

theorem sharedLimitCheckCached_eq {bank : CeilingBank} {cache : CeilingBankLengths}
    (cached : bank.lengthTree=cache) (span offset : ℕ) (stages ceiling : ℕ → ℕ) (first count : ℕ) :
    sharedLimitCheckCached bank cache span offset stages ceiling first count =
      sharedLimitCheck bank span offset stages ceiling first count := by
  subst cache
  simp only [sharedLimitCheck,sharedLimitCheckCached,CeilingBank.lengthTree_get,
    CeilingStageLengths.lane_eq,CeilingLane.lengthTree_size,CeilingLane.fastGet_eq]

theorem sharedLimitCheckCached_append {bank : CeilingBank} {cache : CeilingBankLengths}
    {span offset : ℕ} {stages ceiling : ℕ → ℕ} {first left right count : ℕ}
    (size : left+right=count)
    (before : sharedLimitCheckCached bank cache span offset stages ceiling first left=true)
    (later : sharedLimitCheckCached bank cache span offset stages ceiling (first+left) right=true) :
    sharedLimitCheckCached bank cache span offset stages ceiling first count=true := by
  unfold sharedLimitCheckCached at *
  rw [←size,←List.range'_append_1,List.all_append,before,later]
  rfl

private def numeral (node : Expr) : TermElabM ℕ := do
  let some n := LegendreP2.ProofNumeral.read? node
    | throwError "expected a literal ceiling subtree length"
  return n

private partial def laneLengthExpr (node : Expr) : TermElabM (ℕ × Expr) := do
  let args := node.getAppArgs
  match node.getAppFn with
  | .const name _ =>
    if name == ``CeilingLane.broad || name == ``CeilingLane.data then
      let count ← numeral args[0]!
      return (count,mkApp (mkConst ``CeilingLengthTree.leaf) (mkNatLit count))
    else if name == ``CeilingLane.join then
      let (leftSize,left) ← laneLengthExpr args[0]!
      let (rightSize,right) ← laneLengthExpr args[1]!
      return (leftSize+rightSize,mkApp4 (mkConst ``CeilingLengthTree.fork)
        (mkNatLit (leftSize+rightSize)) (mkNatLit leftSize) left right)
    else throwError "unexpected ceiling lane constructor {name}"
  | _ => throwError "expected an archive ceiling lane"

private def stageLengthExpr (node : Expr) : TermElabM Expr := do
  let some value := (← getConstInfo node.constName!).value? | throwError "opaque ceiling stage"
  unless value.getAppFn.isConstOf ``CeilingStage.mk do throwError "unexpected ceiling stage"
  let args := value.getAppArgs
  let (_,narrow) ← laneLengthExpr args[0]!
  let (_,wide) ← laneLengthExpr args[1]!
  return mkApp2 (mkConst ``CeilingStageLengths.mk) narrow wide

private partial def bankLengthExpr (node : Expr) : TermElabM Expr := do
  let args := node.getAppArgs
  match node.getAppFn with
  | .const name _ =>
    if name == ``CeilingBank.leaf then
      return mkApp (mkConst ``CeilingBankLengths.leaf) (← stageLengthExpr args[0]!)
    else if name == ``CeilingBank.join then
      return mkApp3 (mkConst ``CeilingBankLengths.join) args[0]!
        (← bankLengthExpr args[1]!) (← bankLengthExpr args[2]!)
    else throwError "unexpected ceiling bank constructor {name}"
  | _ => throwError "expected an archive ceiling bank"

elab "fiveCeilingLengthCache%" bank:ident : term => do
  let archive ← elabTermAndSynthesize bank (some (mkConst ``CeilingBank))
  let some value := (← getConstInfo archive.constName!).value? | throwError "opaque ceiling bank"
  bankLengthExpr value

open Lean Meta in
private partial def replayCachedLimits (tag : Name) (data : Array Expr) (count first past : ℕ) : TermElabM Expr := do
  let start := 128*first
  let length := min count (128*past)-start
  let proof ← if past=first+1 then mkEqRefl (mkConst ``Bool.true) else do
    let cut := (first+past)/2
    let left := 128*cut-start
    let right := length-left
    let early ← replayCachedLimits tag data count first cut
    let late ← replayCachedLimits tag data count cut past
    pure (mkAppN (mkConst ``sharedLimitCheckCached_append)
      (data ++ #[mkNatLit start,mkNatLit left,mkNatLit right,mkNatLit length,
        ←mkEqRefl (mkNatLit length),early,late]))
  let name := Name.str tag s!"limits{first}_{past}"
  let lhs := mkAppN (mkConst ``sharedLimitCheckCached) (data ++ #[mkNatLit start,mkNatLit length])
  let type ← mkEq lhs (mkConst ``Bool.true)
  addDecl (.thmDecl {name,levelParams:=[],type,value:=proof})
  return mkConst name

open Lean Meta in
elab "fiveSharedLimitCached%" bank:term "," cache:term "," span:num "," offset:num ","
    stages:term "," ceiling:term "," count:num : term => do
  let n := count.getNat
  unless n > 0 do throwError "a cached limit check needs a positive count"
  let book ← elabTermAndSynthesize bank (some (mkConst ``CeilingBank))
  let lengths ← elabTermAndSynthesize cache (some (mkConst ``CeilingBankLengths))
  let fnType ← mkArrow (mkConst ``Nat) (mkConst ``Nat)
  let stage ← elabTermAndSynthesize stages (some fnType)
  let value ← elabTermAndSynthesize ceiling (some fnType)
  let name ← mkFreshUserName `sharedCachedLimits
  replayCachedLimits name #[book,lengths,mkNatLit span.getNat,mkNatLit offset.getNat,stage,value]
    n 0 ((n+127)/128)

theorem lengthTree_join {left right : CeilingBank} {cachedLeft cachedRight : CeilingBankLengths}
    (count : ℕ) (first : left.lengthTree=cachedLeft) (second : right.lengthTree=cachedRight) :
    (CeilingBank.join count left right).lengthTree=
      CeilingBankLengths.join count cachedLeft cachedRight := by
  rw [CeilingBank.lengthTree,first,second]

open Lean Meta in
private partial def replayLengthTree (cutDepth : ℕ) (bank cache : Expr) : TermElabM Expr := do
  if cutDepth=0 || bank.getAppFn.isConstOf ``CeilingBank.leaf then
    let type ← mkEq (mkApp (mkConst ``CeilingBank.lengthTree) bank) cache
    let name ← mkFreshUserName `checkedLengths
    addDecl (.thmDecl {name,levelParams:=[],type,value:=←mkEqRefl cache})
    return mkConst name
  let code := bank.getAppArgs
  let lengths := cache.getAppArgs
  unless bank.getAppFn.isConstOf ``CeilingBank.join &&
      cache.getAppFn.isConstOf ``CeilingBankLengths.join do throwError "unmatched ceiling tree"
  let early ← replayLengthTree (cutDepth-1) code[1]! lengths[1]!
  let late ← replayLengthTree (cutDepth-1) code[2]! lengths[2]!
  return mkAppN (mkConst ``lengthTree_join)
    #[code[1]!,code[2]!,lengths[1]!,lengths[2]!,code[0]!,early,late]

elab "fiveCeilingLengthProof%" bank:ident "," cache:ident "," cutDepth:num : term => do
  let orig ← elabTermAndSynthesize bank (some (mkConst ``CeilingBank))
  let cached ← elabTermAndSynthesize cache (some (mkConst ``CeilingBankLengths))
  let some bankValue := (← getConstInfo orig.constName!).value? | throwError "opaque ceiling bank"
  let some cacheValue := (← getConstInfo cached.constName!).value? | throwError "opaque ceiling cache"
  replayLengthTree cutDepth.getNat bankValue cacheValue

#print axioms sharedLimitCheckCached_eq

end OppermannP2.HalfTerminalFive
