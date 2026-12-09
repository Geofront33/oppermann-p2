import ExtendedMarkReadback
import ExtendedHardWords

/-! Verify a batch of the widened recurrence from its endpoints. The
word arithmetic is shared across rows and independent of the fee data. -/

namespace OppermannP2.CoupledLattice.Packed.Extended

open LegendreP2 FiniteSieve HalfTerminalQuadratic
open HalfTerminalQuadratic.Shared
open CoupledSingleton (Frame)
open Simd.Cache (make)
open HalfTerminalFive.RefinedImplicit (layout_group_score)
open private next_level stage_le from OppermannP2.HalfTerminalSharedRestart

structure State where
  hard : FiniteSieve.Packed.Pair
  mark : Words
  carry : ℕ

def State.frame (last : ℕ) (state : State) : Frame :=
  frameOf last ⟨state.hard.a,state.hard.b⟩ state.mark state.carry

private abbrev capNat (trim i : ℕ) : ℕ := Restart.level 128 i-2*trim

private theorem capNat_mono (trim i : ℕ) : capNat trim i ≤ capNat trim (i+1) := by
  unfold capNat
  rw [next_level]
  exact Nat.sub_le_sub_right (stage_le 128 i) _

private theorem score_pos (i : ℕ) : 0 < (Rebased.group i).score := by
  rw [Rebased.group,layout_group_score]
  exact (by decide : 0 < HalfTerminalFive.Layout.level 0).trans_le
    (HalfTerminalFive.Layout.level_mono (Nat.zero_le _))

def advanceState (reference last trim i : ℕ) (old : State) : Option State := do
  let g := Rebased.group i
  let masks := make (reference+512)
  let hard ← Rebased.ExtendedHard.stage (Simd.Cache.words (reference+512) masks)
    (reference+511) terminalHigh g old.hard
  let carry ← capStep (reference+512) masks old.carry (capNat trim (i+1)-capNat trim i) old.hard.a
  let center := reference+2-trim
  let controls ← formControls last center (capNat trim i) (capNat trim (i+1)) g.score
  let input := actualInput last g old.carry carry ⟨old.hard.a,old.hard.b⟩ ⟨hard.a,hard.b⟩ (controlOnly controls)
  let mark ← stoppedStep last center (capNat trim (i+1)) input old.mark
  return ⟨hard,mark,carry⟩

theorem advanceState_refines {reference last trim i : ℕ} {old new : State}
    (capacity : last+1 ≤ 2^11) (top : FiniteFeeChord.latticeTop last=reference+511)
    (trimFits : trim ≤ reference+2)
    (checked : advanceState reference last trim i old=some new) :
    Rebased.Refines reference (Rebased.stage reference trim (old.frame last) i) (new.frame last) := by
  simp only [advanceState,bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at checked
  obtain ⟨hard,hardGood,carry,carryGood,masks,controlsGood,mark,markGood,rfl⟩ := checked
  have score := score_pos i
  rw [Simd.Cache.words_eq,Simd.leanWords_eq] at hardGood
  have hardAgrees := Rebased.ExtendedHard.stage_agrees Simd.words_correct score hardGood
  have ordinary (s : ℕ) (live : s ≤ reference+511) :
      (denseTable ⟨hard.a,hard.b⟩).pos s =
        (Rebased.cappedStep Grid.Q reference terminalHigh (Rebased.group i) (denseTable ⟨old.hard.a,old.hard.b⟩)).pos s ∧
      (denseTable ⟨hard.a,hard.b⟩).neg s =
        (Rebased.cappedStep Grid.Q reference terminalHigh (Rebased.group i) (denseTable ⟨old.hard.a,old.hard.b⟩)).neg s :=
    let ⟨upper,lower⟩ := hardAgrees s live
    ⟨upper.symm,lower.symm⟩
  have gap : ((capNat trim (i+1)-capNat trim i:ℕ):ℤ) = Rebased.stageCap trim (i+1)-Rebased.stageCap trim i :=
    Int.natCast_sub (capNat_mono trim i)
  have center_eq : ((reference+2-trim:ℕ):ℤ) = Rebased.center reference trim := by
    rw [Nat.cast_sub trimFits,Int.natCast_add]
    rfl
  rw [center_eq] at markGood
  have coefficients (lane : ℕ) (live : lane < FiniteFeeChord.latticeLength last) :=
    validCoefficients_of_formed capacity score controlsGood lane live
  exact actual_stage_refines (control:=controlOnly masks) capacity top score
    (fun lane live => by simpa only [center_eq,Rebased.stageCap,capNat] using coefficients lane live) ordinary gap carryGood markGood

def run (reference last trim start : ℕ) (seed : State) : ℕ → Option State
  | 0 => some seed
  | count+1 => (run reference last trim start seed count).bind (advanceState reference last trim (start+count))

theorem run_add (reference last trim start : ℕ) (seed : State) (m n : ℕ) :
    run reference last trim start seed (m+n) =
      (run reference last trim start seed m).bind (fun middle => run reference last trim (start+m) middle n) := by
  induction n with
  | zero => cases run reference last trim start seed m <;> simp [run]
  | succ n ih =>
    rw [Nat.add_succ,run,ih]
    cases run reference last trim start seed m <;> simp [run,Nat.add_assoc]

theorem run_join {reference last trim start m n : ℕ} {seed middle finish : State}
    (left : run reference last trim start seed m=some middle)
    (right : run reference last trim (start+m) middle n=some finish) :
    run reference last trim start seed (m+n)=some finish := by
  rw [run_add,left]
  exact right

private theorem run_prefix {reference last trim start m n : ℕ} {seed finish : State}
    (before : m ≤ n) (checked : run reference last trim start seed n=some finish) :
    ∃ mid, run reference last trim start seed m=some mid := by
  obtain ⟨tail,rfl⟩ := Nat.exists_eq_add_of_le before
  rw [run_add] at checked
  obtain ⟨mid,success,_⟩ := Option.bind_eq_some_iff.mp checked
  exact ⟨mid,success⟩

def atStage (reference last trim start : ℕ) (seed : State) (i : ℕ) : State :=
  (run reference last trim start seed i).getD seed

theorem run_step {reference last trim start count i : ℕ} {seed finish : State}
    (capacity : last+1 ≤ 2^11) (top : FiniteFeeChord.latticeTop last=reference+511)
    (trimFits : trim ≤ reference+2)
    (before : i < count) (checked : run reference last trim start seed count=some finish) :
    Rebased.Refines reference
      (Rebased.stage reference trim ((atStage reference last trim start seed i).frame last) (start+i))
      ((atStage reference last trim start seed (i+1)).frame last) := by
  obtain ⟨old,hOld⟩ := run_prefix before.le checked
  obtain ⟨new,hNew⟩ := run_prefix (Nat.succ_le_of_lt before) checked
  have transition := hNew
  rw [run,hOld] at transition
  have step : advanceState reference last trim (start+i) old=some new := transition
  simpa only [atStage,hOld,hNew,Option.getD_some] using advanceState_refines capacity top trimFits step

theorem verifiedReplay_of_run {reference last trim count : ℕ} {seed finish : State} {initial : Table}
    (capacity : last+1 ≤ 2^11) (top : FiniteFeeChord.latticeTop last=reference+511)
    (trimFits : trim ≤ reference+2)
    (initialChecked : Rebased.Refines reference (Frame.seed initial (Rebased.center reference trim)) (seed.frame last))
    (rank : ∀ i < count, 2*(Rebased.group i).score ≤ terminalHigh)
    (checked : run reference last trim 0 seed count=some finish) :
    Rebased.VerifiedReplay reference trim initial (fun i => (atStage reference last trim 0 seed i).frame last) count := by
  refine ⟨initialChecked,rank,?_⟩
  intro i before
  simpa only [Nat.zero_add] using run_step capacity top trimFits before checked

#print axioms advanceState_refines
#print axioms verifiedReplay_of_run

end OppermannP2.CoupledLattice.Packed.Extended
