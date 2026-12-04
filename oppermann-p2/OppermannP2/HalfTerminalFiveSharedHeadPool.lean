import OppermannP2.HalfTerminalFiveSharedBatch

/-! Reuse a checked ceiling when a row uses the same stage and physical address. -/

namespace OppermannP2.HalfTerminalFive.SharedBatch

open Lean Meta Elab Term

set_option Elab.async false
set_option maxRecDepth 30000

def checkRange (check : ℕ → Bool) (first count : ℕ) : Bool :=
  (List.range' first count).all check

theorem checkRange_append {check : ℕ → Bool} {first left right count : ℕ}
    (length : left+right=count) (early : checkRange check first left=true)
    (late : checkRange check (first+left) right=true) : checkRange check first count=true := by
  unfold checkRange at *
  rw [←length, ←List.range'_append_1, List.all_append, early, late]
  rfl

def cachedAt (bank : CeilingBank) (lengths : CeilingBankLengths) (span address stage price : ℕ) : Bool :=
  let lane := (bank.get stage).lane span
  let sizes := (lengths.get stage).lane span
  decide (address < sizes.size ∧ lane.fastGet sizes address≤price)

theorem cachedAt_eq {bank : CeilingBank} {lengths : CeilingBankLengths}
    (same : bank.lengthTree=lengths) (span address stage price : ℕ) :
    cachedAt bank lengths span address stage price =
      decide (address < ((bank.get stage).lane span).size ∧ ((bank.get stage).lane span).get address≤price) := by
  subst lengths
  simp only [cachedAt,CeilingBank.lengthTree_get,CeilingStageLengths.lane_eq,
    CeilingLane.fastGet_eq,CeilingLane.lengthTree_size]

structure HeadPool (bank : CeilingBank) (span : ℕ) where
  origin : ℕ
  count : ℕ
  stage : ℕ → ℕ
  ceiling : ℕ → ℕ
  valid : ∀ j < count, stage j≤cap →
    origin+j < ((bank.get (stage j)).lane span).size ∧
      ((bank.get (stage j)).lane span).get (origin+j)≤ceiling j

def checkPoolAt (bank : CeilingBank) (lengths : CeilingBankLengths) (span origin : ℕ)
    (stages prices : ℕ → ℕ) (j : ℕ) : Bool :=
  if stages j≤cap then cachedAt bank lengths span (origin+j) (stages j) (prices j) else true

def headPoolOfCheck {bank : CeilingBank} {lengths : CeilingBankLengths} {span origin count : ℕ}
    (same : bank.lengthTree=lengths) (stages prices : ℕ → ℕ)
    (accepted : checkRange (checkPoolAt bank lengths span origin stages prices) 0 count=true) :
    HeadPool bank span where
  origin := origin
  count := count
  stage := stages
  ceiling := prices
  valid j inside used := by
    have atIndex := List.all_eq_true.mp accepted j
      (List.mem_range'_1.mpr ⟨Nat.zero_le _, by simpa using inside⟩)
    rw [checkPoolAt,ite_eq_left used,cachedAt_eq same,decide_eq_true_eq] at atIndex
    exact atIndex

def checkWithPoolAt (bank : CeilingBank) (lengths : CeilingBankLengths) (span : ℕ)
    (pool : HeadPool bank span) (sharedStages address stage price : ℕ) : Bool :=
  let j := address-pool.origin
  if sharedStages.testBit stage then
    if pool.origin≤address ∧ j < pool.count ∧ stage≤cap ∧
        pool.stage j=stage ∧ pool.ceiling j≤price then true
    else cachedAt bank lengths span address stage price
  else cachedAt bank lengths span address stage price

private theorem withPool_sound {bank : CeilingBank} {lengths : CeilingBankLengths} {span : ℕ}
    (same : bank.lengthTree=lengths) (pool : HeadPool bank span)
    {sharedStages address stage price : ℕ} (accepted : checkWithPoolAt bank lengths span pool sharedStages
      address stage price=true) :
    address < ((bank.get stage).lane span).size ∧ ((bank.get stage).lane span).get address≤price := by
  unfold checkWithPoolAt at accepted
  dsimp only at accepted
  split at accepted
  · split at accepted
    · rename_i live
      obtain ⟨early,within,used,exactStage,budget⟩ := live
      have sameAddress := Nat.add_sub_of_le early
      have proved := pool.valid (address-pool.origin) within (by rw [exactStage]; exact used)
      rw [sameAddress,exactStage] at proved
      exact ⟨proved.1,proved.2.trans budget⟩
    · exact of_decide_eq_true (by simpa only [cachedAt_eq same] using accepted)
  · exact of_decide_eq_true (by simpa only [cachedAt_eq same] using accepted)

def checkHeadAt {bank : CeilingBank} (lengths : CeilingBankLengths) {span : ℕ}
    (pool : HeadPool bank span) (activeStages offset : ℕ) (stages prices : ℕ → ℕ) (j : ℕ) : Bool :=
  checkWithPoolAt bank lengths span pool activeStages (offset+j) (stages j) (prices j)

theorem sharedLimitCheck_of_pool {bank : CeilingBank} {lengths : CeilingBankLengths} {span : ℕ}
    (same : bank.lengthTree=lengths) (pool : HeadPool bank span)
    (activeStages offset first count : ℕ) (stages prices : ℕ → ℕ)
    (checked : checkRange (checkHeadAt lengths pool activeStages offset stages prices) first count=true) :
    sharedLimitCheck bank span offset stages prices first count=true := by
  apply List.all_eq_true.mpr
  intro j member
  exact decide_eq_true (withPool_sound same pool (List.all_eq_true.mp checked j member))


def stagesWithPrefix (size : ℕ) (prefixStage suffixStage : ℕ → ℕ) (k : ℕ) : ℕ :=
  if k < 1664+size then prefixStage k else suffixStage k

theorem stagesWithPrefix_checked {size rest count : ℕ} {prefixStage suffixStage : ℕ → ℕ}
    (length : size+rest=count)
    (early : SharedReceipts.checkStages prefixStage cap 1664 size=true)
    (late : SharedReceipts.checkStages suffixStage cap (1664+size) rest=true) :
    SharedReceipts.checkStages (stagesWithPrefix size prefixStage suffixStage) cap 1664 count=true := by
  apply List.all_eq_true.mpr
  intro k member
  have domain := List.mem_range'_1.mp member
  by_cases before : k < 1664+size
  · have accepted := List.all_eq_true.mp early k (List.mem_range'_1.mpr ⟨domain.1,before⟩)
    simpa only [stagesWithPrefix,ite_eq_left before] using accepted
  · have accepted := List.all_eq_true.mp late k
      (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    simpa only [stagesWithPrefix,ite_eq_right before] using accepted


private partial def replayHeadRange (tag : Name) (test : Expr) (count first past : ℕ) : TermElabM Expr := do
  let start := 128*first
  let length := min count (128*past)-start
  let proof ← if past=first+1 then mkEqRefl (mkConst ``Bool.true) else do
    let mid := (first+past)/2
    let left := 128*mid-start
    let right := length-left
    let early ← replayHeadRange tag test count first mid
    let late ← replayHeadRange tag test count mid past
    return mkAppN (mkConst ``checkRange_append) #[test,mkNatLit start,mkNatLit left,mkNatLit right,
      mkNatLit length,←mkEqRefl (mkNatLit length),early,late]
  let name := Name.str tag s!"part{first}_{past}"
  let lhs := mkApp3 (mkConst ``checkRange) test (mkNatLit start) (mkNatLit length)
  let type ← mkEq lhs (mkConst ``Bool.true)
  addDecl (.thmDecl {name,levelParams:=[],type,value:=proof})
  return mkConst name

elab "fiveHeadRange%" test:term "," count:num : term => do
  let n := count.getNat
  unless n>0 do throwError "a head range check needs a positive count"
  let test ← elabTermAndSynthesize test (some (←mkArrow (mkConst ``Nat) (mkConst ``Bool)))
  let tag ← mkFreshUserName `checkHeadRange
  replayHeadRange tag test n 0 ((n+127)/128)

#print axioms stagesWithPrefix_checked
#print axioms headPoolOfCheck
#print axioms sharedLimitCheck_of_pool

end OppermannP2.HalfTerminalFive.SharedBatch
