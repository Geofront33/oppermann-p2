import OppermannP2.HalfTerminalFiveLimitBank
import OppermannP2.HalfTerminalFiveSharedTail

/-! Check each shared tail address once against its archived stage. -/

namespace OppermannP2.HalfTerminalFive

open Lean Meta Elab Term

set_option Elab.async false
set_option maxRecDepth 40000

def sharedLimitCheck (bank : CeilingBank) (span offset : ℕ) (stages ceiling : ℕ → ℕ)
    (first count : ℕ) : Bool :=
  (List.range' first count).all fun j =>
    let lane := (bank.get (stages j)).lane span
    decide (offset+j<lane.size ∧ lane.get (offset+j)≤ceiling j)

theorem sharedLimitCheck_append {bank : CeilingBank} {span offset : ℕ} {stages ceiling : ℕ → ℕ}
    {first left right count : ℕ} (length : left+right=count)
    (head : sharedLimitCheck bank span offset stages ceiling first left=true)
    (tail : sharedLimitCheck bank span offset stages ceiling (first+left) right=true) :
    sharedLimitCheck bank span offset stages ceiling first count=true := by
  unfold sharedLimitCheck at *
  rw [←length,←List.range'_append_1,List.all_append,head,tail]
  rfl

theorem sharedLimitCheck_sound {bank : CeilingBank} {span offset first count j : ℕ}
    {stages ceiling : ℕ → ℕ} (inside : first≤j) (endBefore : j<first+count)
    (checked : sharedLimitCheck bank span offset stages ceiling first count=true) :
    (bank.get (stages j)).toLimits.read span (offset+j) ≤ ceiling j := by
  have member : j∈List.range' first count := List.mem_range'_1.mpr ⟨inside,endBefore⟩
  obtain ⟨live,bound⟩ := of_decide_eq_true (List.all_eq_true.mp checked j member)
  rw [CeilingStage.toLimits_read _ live]
  exact_mod_cast bound

def sharedTailOfCheckedLimits (bank : CeilingBank) (span offset count cap : ℕ)
    (stages ceiling : ℕ → ℕ) (start : offset=sharedStart span) (spanSize : offset+count=33121+span)
    (bounded : ∀ j, j<count → stages j≤cap)
    (checked : sharedLimitCheck bank span offset stages ceiling 0 count=true) :
    SharedTail (fun j => (bank.get j).toLimits) span cap where
  stage a := stages (a-offset)
  ceiling a := ceiling (a-offset)
  receipt a early late := by
    have active : offset≤a := by simpa only [start] using early
    have live : a-offset<count := by omega
    refine ⟨bounded (a-offset) live,?_⟩
    have bound := sharedLimitCheck_sound (j:=a-offset) (Nat.zero_le _) (by simpa using live) checked
    rw [Nat.add_sub_of_le active] at bound
    exact bound

private partial def replayChecks (tag : Name) (data : Array Expr) (count first past : ℕ) : TermElabM Expr := do
  let start := 128*first
  let len := min count (128*past)-start
  let proof ← if past=first+1 then mkEqRefl (mkConst ``Bool.true) else do
    let mid := (first+past)/2
    let left := 128*mid-start
    let right := len-left
    let earlier ← replayChecks tag data count first mid
    let later ← replayChecks tag data count mid past
    pure (mkAppN (mkConst ``sharedLimitCheck_append)
      (data ++ #[mkNatLit start,mkNatLit left,mkNatLit right,mkNatLit len,
        ←mkEqRefl (mkNatLit len),earlier,later]))
  let name := Name.str tag s!"block{first}_{past}"
  let lhs := mkAppN (mkConst ``sharedLimitCheck) (data ++ #[mkNatLit start,mkNatLit len])
  let type ← mkEq lhs (mkConst ``Bool.true)
  addDecl (.thmDecl {name,levelParams:=[],type,value:=proof})
  return mkConst name

elab "fiveSharedLimitCheck%" bank:term "," span:num "," start:num "," stages:term ","
    ceiling:term "," count:num : term => do
  let n := count.getNat
  unless n>0 do throwError "the shared limit check needs at least one quote"
  let bank ← elabTermAndSynthesize bank (some (mkConst ``CeilingBank))
  let fnType ← mkArrow (mkConst ``Nat) (mkConst ``Nat)
  let stages ← elabTermAndSynthesize stages (some fnType)
  let ceiling ← elabTermAndSynthesize ceiling (some fnType)
  replayChecks ((←getCurrNamespace) ++ `sharedLimit) #[bank,mkNatLit span.getNat,mkNatLit start.getNat,stages,ceiling]
    n 0 ((n+127)/128)

open private checkReceiptEquality from OppermannP2.HalfTerminalFiveReceiptArithmetic

elab "fiveLimitAgreement%" loaded:term : term <= expected => do
  let caps ← elabTermAndSynthesize loaded (some (mkConst ``Limits))
  checkReceiptEquality expected caps

#print axioms sharedLimitCheck_sound
#print axioms sharedTailOfCheckedLimits

end OppermannP2.HalfTerminalFive
