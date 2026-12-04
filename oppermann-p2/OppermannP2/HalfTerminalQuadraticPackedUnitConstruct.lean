import OppermannP2.HalfTerminalQuadraticPackedUnitSavedAgreement

/-! Construct each packed transition from its verified pieces without a second scan. -/

namespace OppermannP2.HalfTerminalQuadratic.PackedUnitBatch

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.FiniteSieve.Packed (Pair)
open PackedUnitStage (ColumnChecked Piece packed)
open PackedUnitTruncation.MarkHigher1601 (unitRead)
open CompressedSchedule
open private replace buildChannel buildChannel_hard forcePair forcePair_eq
  from OppermannP2.HalfTerminalQuadraticPackedUnitBatch

set_option Elab.async false
set_option maxRecDepth 5000
noncomputable section

private def Materialized (p : Program) (before saved : PackedStage) (m : ℕ) (up : Bool) : Prop :=
  ∃ pieces, PackedUnitThin.materialize (p.context before saved) m up ((m+1)*p.group.score)
        (p.routes m up)=some pieces ∧
    packed (p.context before saved) m pieces=saved.word m up

private theorem replace_own (state : PackedStage) (m : ℕ) (small : m < 4) (value : Pair) :
    (replace state m value).channel m=value := by
  interval_cases m <;> rfl

private theorem replace_before (state : PackedStage) {m i : ℕ} (small : m < 4) (prior : i < m)
    (value : Pair) :
    (replace state m value).channel i=state.channel i := by
  interval_cases m <;> interval_cases i <;> rfl

private theorem built_before {p : Program} {before a b : PackedStage} {m i : ℕ} (small : m < 4)
    (later : i < m) (done : buildChannel p before a m=some b) :
    b.channel i=a.channel i := by
  simp only [buildChannel,bind,Option.bind_eq_some_iff,forcePair_eq,Option.some.injEq] at done
  obtain ⟨_,_,_,_,rfl⟩ := done
  exact replace_before _ small later _

private theorem built_new {p : Program} {before a b : PackedStage} {m : ℕ} (small : m < 4)
    (done : buildChannel p before a m=some b) (up : Bool) :
    Materialized p before b m up := by
  have hard := buildChannel_hard done
  have previous (higher : 0 < m) : a.channel (m-1)=b.channel (m-1) :=
    (built_before small (by omega : m-1 < m) done).symm
  simp only [buildChannel,bind,Option.bind_eq_some_iff,forcePair_eq,Option.some.injEq] at done
  obtain ⟨upper,hu,lower,hl,rfl⟩ := done
  cases up
  · refine ⟨lower,?_,?_⟩
    · rw [←materialize_saved small hard.symm previous]
      exact hl
    · simp only [PackedStage.word,replace_own _ _ small,ite_false,Bool.false_eq_true]
      rfl
  · refine ⟨upper,?_,?_⟩
    · rw [←materialize_saved small hard.symm previous]
      exact hu
    · simp only [PackedStage.word,replace_own _ _ small,ite_true]
      rfl

private theorem preserve_materialized {p : Program} {before a b : PackedStage} {m i : ℕ} {up : Bool}
    (small : m < 4) (later : i < m) (done : buildChannel p before a m=some b)
    (already : Materialized p before a i up) : Materialized p before b i up := by
  obtain ⟨pieces,chosen,assembled⟩ := already
  have prior (_ : 0 < i) : a.channel (i-1)=b.channel (i-1) :=
    (built_before small (by omega : i-1 < m) done).symm
  have same := (buildChannel_hard done).symm
  refine ⟨pieces,?_,?_⟩
  · rw [←materialize_saved (later.trans small) same prior]
    exact chosen
  · change packed (p.context before a) i pieces=b.word i up
    rw [assembled,PackedStage.word,PackedStage.word,built_before small later done]

private def fill (p : Program) (before : PackedStage) : ℕ → PackedStage → Option PackedStage
  | 0,initial => some initial
  | k+1,initial => do
    let state ← fill p before k initial
    buildChannel p before state k

private theorem fill_parts {p : Program} {before initial completed : PackedStage} {k : ℕ}
    (small : k ≤ 4) (done : fill p before k initial=some completed) :
    completed.hard=initial.hard ∧ ∀ m < k,∀ up,Materialized p before completed m up := by
  induction k generalizing completed with
  | zero =>
    have same := Option.some.inj done
    subst completed
    refine ⟨rfl,?_⟩
    intro m impossible up
    omega
  | succ k earlier =>
    obtain ⟨earlierState,ready,more⟩ := Option.bind_eq_some_iff.mp done
    have prior := earlier (Nat.le_of_succ_le small) ready
    have active : k < 4 := small
    refine ⟨(buildChannel_hard more).trans prior.1,?_⟩
    intro m live up
    by_cases old : m < k
    · exact preserve_materialized active old more (prior.2 m old up)
    · have equal : m=k := by omega
      subst m
      exact built_new active more up

def stepConstruct (before : PackedStage) (p : Program) : Option PackedStage := do
  let hard ← Simd.stage HardReplay.ops terminalHigh p.group before.hard
  forcePair hard fun ready => fill p before 4 ⟨ready,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩

theorem stepConstruct_sound {before completed : PackedStage} {p : Program} {j n A lo hi : ℕ}
    (done : stepConstruct before p=some completed) (parameters : Parameters p j)
    (within : j < count) (positive : 0 < j)
    (prior : (unitRead before).Sound Grid.Q n A lo (level j) false (priorAt 0) (markedAt j) weight)
    (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n)
    (scope : hi ≤ 31552) (side : A=n^2 ∨ A=n*(n+1)) :
    (unitRead completed).Sound Grid.Q n A lo (level (j+1)) false (priorAt 0) (markedAt (j+1)) weight := by
  simp only [stepConstruct,bind,Option.bind_eq_some_iff,forcePair_eq] at done
  obtain ⟨hard,hardChecked,words⟩ := done
  obtain ⟨hardPath,materialized⟩ := fill_parts le_rfl words
  let ctx := p.context before completed
  have metadata : PackedUnitSchedule.StageParameters ctx j :=
    ⟨parameters.groupChecked,parameters.levelChecked,parameters.weightChecked,parameters.occupancyChecked⟩
  have verified (m : ℕ) (small : m < 4) (up : Bool) : Nonempty (ColumnChecked ctx m up) := by
    obtain ⟨pieces,selected,assembled⟩ := materialized m small up
    exact ⟨⟨pieces,PackedUnitThin.materialize_sound selected,assembled⟩⟩
  have adjusted : Simd.stage HardReplay.ops terminalHigh p.group before.hard=some completed.hard :=
    hardChecked.trans (congrArg some hardPath.symm)
  exact PackedUnitSchedule.stage_sound metadata parameters.nonempty within positive adjusted
    (fun m small up => Classical.choice (verified m small up)) prior large fits band scope side

def runConstruct : PackedStage → List Program → Option PackedStage
  | before,[] => some before
  | before,p::ps => do
    let next ← stepConstruct before p
    runConstruct next ps

theorem runConstruct_sound {programs : List Program} {before completed : PackedStage} {j n A lo hi : ℕ}
    (done : runConstruct before programs=some completed) (valid : Valid j programs) (positive : 0 < j)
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
    have state := stepConstruct_sound first metadata within positive prior large fits band scope side
    have bound := ih tail later (by omega) state
    simpa only [List.length_cons,show j+1+ps.length=j+(ps.length+1) from by omega] using bound

#print axioms runConstruct_sound

end
end OppermannP2.HalfTerminalQuadratic.PackedUnitBatch
