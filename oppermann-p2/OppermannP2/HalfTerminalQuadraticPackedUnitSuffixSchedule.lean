import OppermannP2.HalfTerminalQuadraticPackedUnitSuffixSound

/-! Connect suffix receipts to the checked compressed prime schedule. -/

namespace OppermannP2.HalfTerminalQuadratic.PackedUnitSuffixSound

open Finset LegendreP2 LegendreP2.FiniteSieve HalfJoint
open LegendreP2.FiniteSieve.SimdWords
open LegendreP2.Joint.Packed (view)
open PackedUnitTruncation.MarkHigher1601 (unitRead)
open PackedUnitThin (Run)
open CompressedSchedule
open private lift localContext from OppermannP2.HalfTerminalQuadraticPackedUnitConstructSuffix
open private lifted_hard lifted_read from OppermannP2.HalfTerminalQuadraticPackedUnitSuffixSound
open private enters_before from OppermannP2.HalfTerminalQuadraticCompressedSchedule

set_option Elab.async false
set_option maxRecDepth 5000
noncomputable section

def readSuffix (offset : ℕ) (state : PackedStage) : TerminalWords := unitRead (lift offset state)

theorem readSuffix_agrees (offset : ℕ) (state : PackedStage) :
    (unitRead state).SameSuffix (readSuffix offset (state.suffix offset)) offset := by
  have index {s : ℕ} (above : offset ≤ s) (word : ℕ) : digit (drop word offset) (s-offset)=digit word s := by
    rw [digit_drop,Nat.add_sub_of_le above]
  constructor
  · intro s above
    let before := state.suffix offset
    change (digit state.hard.a s:ℤ)=(unitRead (lift offset before)).hard.pos s
    rw [(lifted_hard above before).1]
    exact congrArg Int.ofNat (index above state.hard.a).symm
  · intro s above
    let before := state.suffix offset
    change -(digit state.hard.b s:ℤ)=(unitRead (lift offset before)).hard.neg s
    rw [(lifted_hard above before).2]
    exact congrArg (fun z : ℕ => -(z:ℤ)) (index above state.hard.b).symm
  · intro s above m up
    let before := state.suffix offset
    change view (state.word m up) s=(unitRead (lift offset before)).marks m s up
    have lane : before.word m up=drop (state.word m up) offset := by
      cases m with
      | zero => cases up <;> rfl
      | succ m =>
        cases m with
        | zero => cases up <;> rfl
        | succ m => cases m <;> cases up <;> rfl
    rw [lifted_read above, lane]
    exact congrArg (fun z : ℕ => (z:ℤ)-LegendreP2.Joint.Packed.bias) (index above _).symm

theorem crop_agreement {first next : ℕ} {actual : TerminalWords} {state : PackedStage}
    (ordered : first ≤ next) (agreement : actual.SameSuffix (readSuffix first state) first) :
    actual.SameSuffix (readSuffix next (state.suffix (next-first))) next := by
  have slot {s : ℕ} (above : next ≤ s) (word : ℕ) :
      digit (drop word (next-first)) (s-next)=digit word (s-first) := by
    rw [digit_drop,show next-first+(s-next)=s-first by omega]
  constructor
  · intro s above
    refine (agreement.pos s (ordered.trans above)).trans ?_
    change (unitRead (lift first state)).hard.pos s=
      (unitRead (lift next (state.suffix (next-first)))).hard.pos s
    rw [(lifted_hard (ordered.trans above) state).1,
      (lifted_hard above (state.suffix (next-first))).1]
    exact congrArg Int.ofNat (slot above state.hard.a).symm
  · intro s above
    refine (agreement.neg s (ordered.trans above)).trans ?_
    change (unitRead (lift first state)).hard.neg s=
      (unitRead (lift next (state.suffix (next-first)))).hard.neg s
    rw [(lifted_hard (ordered.trans above) state).2,
      (lifted_hard above (state.suffix (next-first))).2]
    exact congrArg (fun z : ℕ => -(z:ℤ)) (slot above state.hard.b).symm
  · intro s above m up
    refine (agreement.mark s (ordered.trans above) m up).trans ?_
    change (unitRead (lift first state)).marks m s up=
      (unitRead (lift next (state.suffix (next-first)))).marks m s up
    have words : (state.suffix (next-first)).word m up=drop (state.word m up) (next-first) := by
      cases m with
      | zero => cases up <;> rfl
      | succ m =>
        cases m with
        | zero => cases up <;> rfl
        | succ m => cases m <;> cases up <;> rfl
    rw [lifted_read (ordered.trans above),lifted_read above,words,view,view,slot above]

def programFrom (previous j : ℕ) (routes : ℕ → Bool → List Run) : PackedUnitBatch.Program :=
  ⟨group j,level previous,level previous-944,hitCap j,routes⟩

def contextFrom (previous j offset : ℕ) (routes : ℕ → Bool → List Run) (before saved : PackedStage) :=
  localContext (programFrom previous j routes) offset before saved

def program (j : ℕ) := programFrom j j

def context (j : ℕ) := contextFrom j j

private theorem advance_of_local {Q n A lo level previousWeight M : ℕ} {initial : Bool}
    {B P : Finset ℕ} {w : ℕ → ℝ} {g : Group} {old : TerminalWords} {base : Table}
    (localProof : (old.advanceLocal base initial Q level previousWeight M g).Sound
      Q n A lo g.score false B P w) :
    (old.advance base initial Q level previousWeight M g).Sound Q n A lo g.score false B P w := by
  constructor
  · intro d s cell
    obtain ⟨pos,neg⟩ := terminalHardAfter_at Q M g old.hard cell.live
    simpa only [TerminalWords.advanceLocal,TerminalWords.advance,pos,neg] using localProof.hard cell
  · intro d s m cell small reachable up
    have mark := TerminalWords.advance_mark_local old base initial up Q level previousWeight M g cell.live m
    simpa only [TerminalWords.advanceLocal,mark] using localProof.marked cell small reachable up

theorem schedule_inputs {previous j n A lo hi : ℕ} {old : TerminalWords}
    (within : j < count) (positive : 0 < previous) (nonempty : 0 < (group j).size)
    (order : previous ≤ j) (unchanged : markedAt previous=markedAt j)
    (prior : old.Sound Grid.Q n A lo (level previous) false (priorAt 0) (markedAt previous) weight)
    (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n)
    (scope : hi ≤ 31552) (side : A=n^2 ∨ A=n*(n+1)) :
    (old.advance HardReplay.base false Grid.Q (level previous) (level previous-944) (hitCap j) (group j)).Sound
      Grid.Q n A lo (group j).score false (priorAt 0) (markedAt (j+1)) weight ∧
    (∀ {d s}, TerminalCell lo (priorAt 0) d s → hardMass Grid.Q n A d (priorAt 0) ≤ HardReplay.base.pos s) ∧
    (∀ p∈markedAt (j+1), 0 ≤ weight p ∧ weight p≤((group j).score-944:ℕ)) := by
  have initial : decide (previous=0)=false := decide_eq_false (by omega)
  have baseBound {d s : ℕ} (cell : TerminalCell lo (priorAt 0) d s) :
      hardMass Grid.Q n A d (priorAt 0) ≤ HardReplay.base.pos s := by
    rw [priorAt_zero] at cell ⊢
    exact (HardReplay.physical_hard (A:=A) large fits band cell).1
  have localProof := CompressedSchedule.advance_sound_from within nonempty order unchanged band scope side
    (show old.Sound Grid.Q n A lo (level previous) (decide (previous=0)) (priorAt 0) (markedAt previous) weight
      from initial.symm ▸ prior)
    (fun cell => baseBound cell)
  rw [initial,←group_score j] at localProof
  have reference := advance_of_local localProof
  have cap (p : ℕ) (member : p∈markedAt (j+1)) : 0 ≤ weight p ∧ weight p≤((group j).score-944:ℕ) := by
    obtain ⟨outside,previous⟩ := mem_sdiff.mp member
    obtain ⟨i,earlier,inGroup⟩ := enters_before outside previous
    have near : i ≤ j := by omega
    rw [weight_on_block (near.trans_lt within) inGroup,group_score i,group_score j]
    exact ⟨Nat.cast_nonneg _,Nat.cast_le.mpr
      (Nat.sub_le_sub_right (level_mono (Nat.succ_le_succ near)) _)⟩
  exact ⟨reference,fun cell => baseBound cell,cap⟩

theorem sound_from {offset previous j n A lo hi : ℕ} {routes : ℕ → Bool → List Run}
    {before saved : PackedStage} {old : TerminalWords}
    (within : j < count) (positive : 0 < previous) (nonempty : 0 < (group j).size)
    (order : previous ≤ j) (unchanged : markedAt previous=markedAt j)
    (prior : old.Sound Grid.Q n A lo (level previous) false (priorAt 0) (markedAt previous) weight)
    (agreement : old.SameSuffix (readSuffix offset before) offset)
    (checked : HardChecked offset (group j) before saved)
    (columns : ∀ m < 4, ∀ up,
      Column (contextFrom previous j offset routes before saved) offset m up (saved.word m up))
    (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n)
    (scope : hi ≤ 31552) (side : A=n^2 ∨ A=n*(n+1)) :
    ∃ next : TerminalWords, next.Sound Grid.Q n A lo (level (j+1)) false (priorAt 0) (markedAt (j+1)) weight ∧
      next.SameSuffix (readSuffix offset saved) offset := by
  obtain ⟨reference,baseBound,cap⟩ := schedule_inputs within positive nonempty order unchanged prior
    large fits band scope side
  have result := physical_suffix (p:=programFrom previous j routes) (certified j).score_pos
    agreement reference checked (fun cell => baseBound cell) cap columns
  simpa only [programFrom,group_score,readSuffix] using result

theorem sound {offset j n A lo hi : ℕ} {routes : ℕ → Bool → List Run}
    {before saved : PackedStage} {old : TerminalWords}
    (within : j < count) (positive : 0 < j) (nonempty : 0 < (group j).size)
    (prior : old.Sound Grid.Q n A lo (level j) false (priorAt 0) (markedAt j) weight)
    (agreement : old.SameSuffix (readSuffix offset before) offset)
    (checked : HardChecked offset (group j) before saved)
    (columns : ∀ m < 4, ∀ up, Column (context j offset routes before saved) offset m up (saved.word m up))
    (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n)
    (scope : hi ≤ 31552) (side : A=n^2 ∨ A=n*(n+1)) :
    ∃ next : TerminalWords, next.Sound Grid.Q n A lo (level (j+1)) false (priorAt 0) (markedAt (j+1)) weight ∧
      next.SameSuffix (readSuffix offset saved) offset :=
  sound_from within positive nonempty le_rfl rfl prior agreement checked columns large fits band scope side

#print axioms readSuffix_agrees
#print axioms crop_agreement
#print axioms sound_from
#print axioms sound

end
end OppermannP2.HalfTerminalQuadratic.PackedUnitSuffixSound
