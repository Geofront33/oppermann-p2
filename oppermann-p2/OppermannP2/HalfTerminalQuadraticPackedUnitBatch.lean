import OppermannP2.HalfTerminalQuadraticPackedUnitThin

/-! A recursive packed replay whose only saved state is the batch endpoint. -/

namespace OppermannP2.HalfTerminalQuadratic.PackedUnitBatch

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.FiniteSieve.Packed (Pair)
open PackedUnitPrograms (Context)
open PackedUnitStage (ColumnChecked packed)
open PackedUnitTruncation.MarkHigher1601 (unitRead)
open CompressedSchedule

set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 0
noncomputable section

structure Program where
  group : Group
  previousLevel : ℕ
  previousWeight : ℕ
  occupancy : ℕ
  routes : ℕ → Bool → List PackedUnitThin.Run

def Program.context (p : Program) (before saved : PackedStage) : Context :=
  ⟨before,saved,p.group,p.previousLevel,p.previousWeight,p.occupancy,
    PackedUnitThin.defaultCorrections before p.group⟩

/-- Match on a word before storing it in a packed predecessor. This keeps the
kernel from traversing a suspended arithmetic expression at each later read. -/
private def forceWord {α : Type} (word : ℕ) (use : ℕ→α) : α :=
  match word with
  | 0 => use 0
  | k+1 => use (k+1)

private def forcePair {α : Type} (pair : Pair) (use : Pair→α) : α :=
  forceWord pair.a fun a => forceWord pair.b fun b => use ⟨a,b⟩

private theorem forceWord_eq {α : Type} (word : ℕ) (use : ℕ→α) :
    forceWord word use=use word := by cases word <;> rfl

private theorem forcePair_eq {α : Type} (pair : Pair) (use : Pair→α) :
    forcePair pair use=use pair := by cases pair; simp only [forcePair,forceWord_eq]

private def replace (stage : PackedStage) (m : ℕ) (pair : Pair) : PackedStage :=
  match m with
  | 0 => {stage with mark0:=pair}
  | 1 => {stage with mark1:=pair}
  | 2 => {stage with mark2:=pair}
  | _ => {stage with mark3:=pair}

private def buildChannel (p : Program) (before current : PackedStage) (m : ℕ) : Option PackedStage := do
  let ctx := p.context before current
  let upper ← PackedUnitThin.materialize ctx m true ((m+1)*p.group.score) (p.routes m true)
  let lower ← PackedUnitThin.materialize ctx m false ((m+1)*p.group.score) (p.routes m false)
  forcePair ⟨packed ctx m upper,packed ctx m lower⟩ fun pair => some (replace current m pair)

def checkColumns (p : Program) (before completed : PackedStage) : Bool :=
  let ctx := p.context before completed
  (List.range 4).all fun m =>
    PackedUnitThin.check ctx m true (p.routes m true) && PackedUnitThin.check ctx m false (p.routes m false)

def step (before : PackedStage) (p : Program) : Option PackedStage := do
  let hard ← Simd.stage HardReplay.ops terminalHigh p.group before.hard
  forcePair hard fun ready => do
    let zero : Pair := ⟨0,0⟩
    let a ← buildChannel p before ⟨ready,zero,zero,zero,zero⟩ 0
    let b ← buildChannel p before a 1
    let c ← buildChannel p before b 2
    let d ← buildChannel p before c 3
    if checkColumns p before d then some d else none

private theorem buildChannel_hard {p : Program} {before current completed : PackedStage} {m : ℕ}
    (done : buildChannel p before current m=some completed) :
    completed.hard=current.hard := by
  unfold buildChannel at done
  simp only [bind,Option.bind_eq_some_iff,forcePair_eq,Option.some.injEq] at done
  obtain ⟨_,_,_,_,rfl⟩ := done
  cases m with
  | zero => rfl
  | succ m =>
    cases m with
    | zero => rfl
    | succ m => cases m <;> rfl

private theorem step_parts {before completed : PackedStage} {p : Program} (done : step before p=some completed) :
    Simd.stage HardReplay.ops terminalHigh p.group before.hard=some completed.hard ∧
      checkColumns p before completed=true := by
  unfold step at done
  simp only [bind,Option.bind_eq_some_iff,forcePair_eq] at done
  obtain ⟨hard,hardDone,a,ha,b,hb,c,hc,d,hd,last⟩ := done
  by_cases checked : checkColumns p before d=true
  · rw [ite_eq_left checked] at last
    obtain rfl := Option.some.inj last
    have joined := (buildChannel_hard hd).trans ((buildChannel_hard hc).trans
      ((buildChannel_hard hb).trans (buildChannel_hard ha)))
    exact ⟨joined.symm ▸ hardDone,checked⟩
  · simp [checked] at last

structure Parameters (p : Program) (j : ℕ) : Prop where
  groupChecked : checkGroup terminalHigh (CompressedSchedule.group j) p.group=true
  levelChecked : p.previousLevel=level j
  weightChecked : p.previousWeight=level j-944
  occupancyChecked : p.occupancy=hitCap j
  nonempty : 0 < p.group.size

theorem step_sound {before completed : PackedStage} {p : Program} {j n A lo hi : ℕ}
    (done : step before p=some completed) (parameters : Parameters p j)
    (within : j < count) (positive : 0 < j)
    (prior : (unitRead before).Sound Grid.Q n A lo (level j) false (priorAt 0) (markedAt j) weight)
    (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n)
    (scope : hi ≤ 31552) (side : A=n^2 ∨ A=n*(n+1)) :
    (unitRead completed).Sound Grid.Q n A lo (level (j+1)) false (priorAt 0) (markedAt (j+1)) weight := by
  obtain ⟨hard,columns⟩ := step_parts done
  let ctx := p.context before completed
  have metadata : PackedUnitSchedule.StageParameters ctx j :=
    ⟨parameters.groupChecked,parameters.levelChecked,parameters.weightChecked,parameters.occupancyChecked⟩
  have column (m : ℕ) (small : m < 4) (up : Bool) : ColumnChecked ctx m up := by
    have pair := List.all_eq_true.mp columns m (List.mem_range.mpr small)
    cases up
    · exact PackedUnitThin.checkedColumn (Bool.and_eq_true_iff.mp pair).2
    · exact PackedUnitThin.checkedColumn (Bool.and_eq_true_iff.mp pair).1
  exact PackedUnitSchedule.stage_sound metadata parameters.nonempty within positive hard column
    prior large fits band scope side

def run : PackedStage → List Program → Option PackedStage
  | state,[] => some state
  | state,p::ps => (step state p).bind fun next => run next ps

def Valid : ℕ → List Program → Prop
  | _,[] => True
  | j,p::ps => Parameters p j ∧ j < count ∧ Valid (j+1) ps

theorem run_sound {programs : List Program} {before completed : PackedStage} {j n A lo hi : ℕ}
    (done : run before programs=some completed) (valid : Valid j programs) (positive : 0 < j)
    (prior : (unitRead before).Sound Grid.Q n A lo (level j) false (priorAt 0) (markedAt j) weight)
    (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n)
    (scope : hi ≤ 31552) (side : A=n^2 ∨ A=n*(n+1)) :
    (unitRead completed).Sound Grid.Q n A lo (level (j+programs.length)) false
      (priorAt 0) (markedAt (j+programs.length)) weight := by
  induction programs generalizing before j with
  | nil =>
    have same := Option.some.inj done
    subst completed
    simpa only [List.length_nil,Nat.add_zero] using prior
  | cons p ps ih =>
    obtain ⟨next,first,tail⟩ := Option.bind_eq_some_iff.mp done
    obtain ⟨metadata,within,later⟩ := valid
    have afterStep := step_sound first metadata within positive prior large fits band scope side
    have result := ih tail later (by omega) afterStep
    simpa only [List.length_cons,show j+1+ps.length=j+(ps.length+1) by omega] using result

#print axioms run_sound

end
end OppermannP2.HalfTerminalQuadratic.PackedUnitBatch
