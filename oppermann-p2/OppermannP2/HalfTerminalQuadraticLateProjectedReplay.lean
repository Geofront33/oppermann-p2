import OppermannP2.HalfTerminalQuadraticLatePackedArchive
import OppermannP2.HalfTerminalQuadraticLateAffineReplay
import OppermannP2.HalfTerminalQuadraticLateProjectedSound

/-! Project the late replay onto the marked columns used by head observations. -/

namespace OppermannP2.HalfTerminalQuadratic.OrdinaryPackedRuns

open Lean Elab Term
open private readBytes from OppermannP2.HalfTerminalQuadraticLatePackedArchive
open private packedWord from OppermannP2.HalfTerminalQuadraticPackedUnitCandidate1601

set_option Elab.async false

/-- Read the two hard columns and five retained mark columns of an archived checkpoint. -/
elab "lateProjectedEndpoint%" path:str : term => do
  let raw ← readBytes path.getString
  let size := OrdinaryPlan.packedSize
  unless raw.size = 80*size do throwError "incorrect late stock endpoint length"
  let signed := fun i => mkRawNatLit (packedWord raw (i*8*size) 0 size)
  let pair := fun a b => mkApp2 (mkConst ``LegendreP2.FiniteSieve.Packed.Pair.mk) a b
  let zero := mkRawNatLit 0
  let marked := mkApp4 (mkConst ``FourPairs.mk) (pair (signed 0) (signed 1))
    (pair (signed 2) (signed 3)) (pair (signed 4) zero) (pair zero zero)
  let hard := fun i => mkRawNatLit (packedWord raw (i*8*size) 0 size - LegendreP2.Joint.Packed.biasWord size)
  return mkApp2 (mkConst ``PackedState.mk) (pair (hard 8) (hard 9)) (mkApp (mkConst ``FourPairs.word) marked)

end OppermannP2.HalfTerminalQuadratic.OrdinaryPackedRuns

namespace OppermannP2.HalfTerminalQuadratic.OrdinaryPlan

open LegendreP2 LegendreP2.FiniteSieve OrdinaryPackedRuns
open LegendreP2.FiniteSieve.Packed (Pair)
open private evalAffineColumn evalAffineColumn_read from OppermannP2.HalfTerminalQuadraticLateAffineReplay
open private evalPair evalPair_read zeroPair from OppermannP2.HalfTerminalQuadraticOrdinaryPackedScan

set_option Elab.async false
set_option maxRecDepth 65000

noncomputable section

variable (plan : OrdinaryPlan)

private def evalProjectedMarks (j : ℕ) (previous : PackedState) (hardWords : Pair)
    (coordinates : FallbackCoordinates) (runs : ℕ → Bool → List Piece) : Option FourPairs := do
  let build := evalAffineColumn plan j previous hardWords coordinates runs
  let a ← evalPair (build 0 zeroPair)
  let b ← evalPair (build 1 a)
  let c ← build 2 b true
  return ⟨a,b,⟨c,0⟩,⟨0,0⟩⟩

/-- The five retained marks use both signs at levels zero and one, and the upper sign at level two. -/
def runProjectedLateStep (j : ℕ) (previous : PackedState) (runs : ℕ → Bool → List Piece) : Option PackedState := do
  let hardWords ← Simd.stage HardReplay.ops terminalHigh (plan.group j) previous.hardWords
  let coordinates ← initFallbackCoordinates hardWords
  let marks ← plan.evalProjectedMarks j previous hardWords coordinates runs
  return ⟨hardWords,marks.word⟩

def scanProjectedLateReads (observe : ℕ → PackedState → Bool) (j : ℕ) (prior : PackedState) :
    List (ℕ → Bool → List Piece) → Option PackedState
  | [] => some prior
  | runs::rest => do
    let result ← plan.runProjectedLateStep j prior runs
    if observe (j+1) result then scanProjectedLateReads observe (j+1) result rest else none

/-- Recover the ordinary pointwise recipe readouts on the five retained columns. -/
theorem projectedLateStep_readouts {j : ℕ} {previous result : PackedState}
    {runs : ℕ → Bool → List Piece} (accepted : plan.runProjectedLateStep j previous runs = some result) :
    ∃ hardCheck : Simd.stage HardReplay.ops terminalHigh (plan.group j) previous.hardWords = some result.hardWords,
      let neighbor (m : ℕ) (up : Bool) := if m=0 then 0 else result.marks (m-1) up
      ∀ m up, m < 2 ∨ (m = 2 ∧ up = true) →
        LateReadColumn (plan.packedContext j previous) packedSize
          ((plan.packedLateInputs hardCheck).withNeighbor (neighbor m up)).regs m up (runs m up) (result.marks m up) := by
  simp only [runProjectedLateStep,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at accepted
  obtain ⟨hardWords,hardCheck,coordinates,ready,marks,checked,rfl⟩ := accepted
  simp only [evalProjectedMarks,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at checked
  obtain ⟨a,ha,b,hb,c,hc,rfl⟩ := checked
  refine ⟨hardCheck,?_⟩
  dsimp only
  let output : PackedState := ⟨hardWords,(⟨a,b,⟨c,0⟩,⟨0,0⟩⟩ : FourPairs).word⟩
  intro m up kept
  rcases kept with small | ⟨rfl,rfl⟩
  · interval_cases m
    · cases up <;> exact evalAffineColumn_read (result:=output) hardCheck ready (evalPair_read ha _)
    · exact evalAffineColumn_read (result:=output) hardCheck ready (evalPair_read hb up)
  · exact evalAffineColumn_read (result:=output) hardCheck ready hc

#print axioms projectedLateStep_readouts

private def projectedLanes : List (ℕ × Bool) := [(0,true),(0,false),(1,true),(1,false),(2,true)]

private theorem projectedLanes_mem {m : ℕ} {up : Bool} (kept : keptLateLane m up) :
    (m,up) ∈ projectedLanes := by
  rcases kept with small | ⟨rfl,rfl⟩
  · interval_cases m <;> cases up <;> decide
  · decide

private def checkProjectedStage (j : ℕ) (runs : ℕ → Bool → List Piece) : Bool :=
  let ctx := plan.packedContext j ⟨⟨0,0⟩,fun _ _ => 0⟩
  projectedLanes.all fun (m,up) => checkProjectedRuns ctx m up ((m+1)*ctx.group.score) (runs m up)

private theorem checkProjectedStage_sound {j m : ℕ} {up : Bool} {runs : ℕ → Bool → List Piece}
    {previous : PackedState} (checked : plan.checkProjectedStage j runs = true) (kept : keptLateLane m up) :
    checkProjectedRuns (plan.packedContext j previous) m up ((m+1)*(plan.group j).score) (runs m up) = true :=
  List.all_eq_true.mp checked (m,up) (projectedLanes_mem kept)

/-- Test recipe dependencies independently of the large integer sieve state. -/
def checkProjectedStages (j : ℕ) : List (ℕ → Bool → List Piece) → Bool
  | [] => true
  | runs::rest => plan.checkProjectedStage j runs && checkProjectedStages (j+1) rest

theorem runProjectedLateStep_sound {j n A lo hi : ℕ} {previous result : PackedState}
    {runs : ℕ → Bool → List Piece} (accepted : plan.runProjectedLateStep j previous runs = some result)
    (closed : plan.checkProjectedStage j runs = true)
    (positive : 0 < j) (within : j < plan.count)
    (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n) (scope : hi ≤ 31296)
    (side : A=n^2 ∨ A=n*(n+1)) (before : plan.ProjectedState n A lo j previous) :
    plan.ProjectedState n A lo (j+1) result := by
  obtain ⟨hardCheck,columns⟩ := plan.projectedLateStep_readouts accepted
  exact plan.step_of_projected_readouts hardCheck
    (fun _ nonzero _ => ite_eq_right (Nat.ne_of_gt nonzero))
    (fun _ _ kept => plan.checkProjectedStage_sound closed kept) columns positive within large fits band scope side before

theorem scanProjectedLateReads_sound {j n A lo hi : ℕ} {prior result : PackedState}
    {runs : List (ℕ → Bool → List Piece)} {observe : ℕ → PackedState → Bool}
    (accepted : plan.scanProjectedLateReads observe j prior runs = some result)
    (closed : plan.checkProjectedStages j runs = true)
    (positive : 0 < j) (within : j+runs.length ≤ plan.count)
    (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n) (scope : hi ≤ 31296)
    (side : A=n^2 ∨ A=n*(n+1)) (before : plan.ProjectedState n A lo j prior) :
    plan.ProjectedState n A lo (j+runs.length) result ∧
      ∀ k, j < k → k ≤ j+runs.length → ∃ atStage : PackedState,
        plan.ProjectedState n A lo k atStage ∧ observe k atStage = true := by
  induction runs generalizing j prior with
  | nil =>
    obtain rfl : prior = result := Option.some.inj accepted
    exact ⟨by simpa using before, by intro k lo hi; simp only [List.length_nil,Nat.add_zero] at hi; omega⟩
  | cons first rest ih =>
    obtain ⟨firstClosed,restClosed⟩ := Bool.and_eq_true_iff.mp closed
    obtain ⟨step,transition,continued⟩ := Option.bind_eq_some_iff.mp accepted
    split at continued
    next read =>
      have later := plan.runProjectedLateStep_sound transition firstClosed positive
        (by simpa using lt_of_lt_of_le (show j < j+(first::rest).length by simp) within) large fits band scope side before
      have shifted : j+1+rest.length = j+(first::rest).length := by simp [Nat.add_assoc,Nat.add_comm]
      obtain ⟨finish,observed⟩ := ih continued restClosed
        (Nat.succ_pos j) (shifted ▸ within) later
      refine ⟨shifted ▸ finish,?_⟩
      intro k lo hi
      by_cases firstSlot : k=j+1
      · subst k
        exact ⟨step,later,read⟩
      · exact observed k (by omega) (shifted ▸ hi)
    · contradiction

#print axioms scanProjectedLateReads_sound

end
end OppermannP2.HalfTerminalQuadratic.OrdinaryPlan
