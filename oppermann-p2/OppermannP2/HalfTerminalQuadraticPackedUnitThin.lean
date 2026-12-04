import OppermannP2.HalfTerminalQuadraticPackedUnitFile

/-! Recompute temporary packed candidate registers instead of storing their numerals. -/

namespace OppermannP2.HalfTerminalQuadratic.PackedUnitThin

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (bias)
open PackedUnitPrograms (Context CorrectionChecked)
open PackedUnitStage

set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 0
noncomputable section

inductive Recipe where
  | truncation (degree : ℕ)
  | fallback
  | neighbor
  | corner (code : ℕ) (price : ℤ)

structure Run where
  stop : ℕ
  recipe : Recipe

local instance (g : Group) (m j stop : ℕ) (up : Bool) : Decidable (Endpoint g m j stop up) := by
  unfold Endpoint legal
  infer_instance

local instance (ctx : Context) (j : ℕ) : Decidable (CorrectionChecked ctx j) := by
  unfold CorrectionChecked
  infer_instance

local instance (ctx : Context) (m : ℕ) (up : Bool) (s code : ℕ) (price : ℤ) :
    Decidable (CornerChecked ctx m up s code price) := by
  unfold CornerChecked
  infer_instance

def defaultCorrections (old : PackedStage) (g : Group) (j : ℕ) : ℕ :=
  (PackedUnitPrograms.masks.mulDiv old.hard.a (g.high (j+1)) true).getD 0

def selectedSource (ctx : Context) (m : ℕ) (up : Bool) (start stop : ℕ) : Recipe→Option Source
  | .truncation j =>
    if Endpoint ctx.group m j stop up ∧ CorrectionChecked ctx j then
      (ctx.evaluate (compile ctx m up (.truncation j 0))).map (.truncation j)
    else none
  | .fallback => (ctx.evaluate (compile ctx m up (.fallback 0))).map .fallback
  | .neighbor =>
    if 0 < m then (ctx.evaluate (compile ctx m up (.neighbor 0))).map .neighbor else none
  | .corner code price =>
    if stop=start+1 ∧ 0 ≤ (bias:ℤ)+price ∧ (bias:ℤ)+price < SimdWords.radix ∧
        CornerChecked ctx m up start code price
    then some (.corner code price) else none

private theorem source_sound {ctx : Context} {m start stop : ℕ} {up : Bool} {recipe : Recipe} {output : Source}
    (done : selectedSource ctx m up start stop recipe=some output) :
    PieceChecked ctx m up start stop output := by
  cases recipe with
  | truncation j =>
    simp only [selectedSource] at done
    split at done
    · next good =>
      obtain ⟨word,value,rfl⟩ := Option.map_eq_some_iff.mp done
      exact .truncation good.1 good.2 value
    · contradiction
  | fallback =>
    obtain ⟨word,value,rfl⟩ := Option.map_eq_some_iff.mp done
    exact .fallback value
  | neighbor =>
    simp only [selectedSource] at done
    split at done
    · next positive =>
      obtain ⟨word,value,rfl⟩ := Option.map_eq_some_iff.mp done
      exact .neighbor positive value
    · contradiction
  | corner code price =>
    simp only [selectedSource] at done
    split at done
    · next good =>
      have same := Option.some.inj done
      subst output
      exact .corner good.1 good.2.1 good.2.2.1 good.2.2.2
    · contradiction

def materialize (ctx : Context) (m : ℕ) (up : Bool) : ℕ→List Run→Option (List Piece)
  | start,[] => if terminalHigh < start then some [] else none
  | start,run::tail => do
      let chosen ← selectedSource ctx m up start run.stop run.recipe
      let rest ← materialize ctx m up run.stop tail
      return ⟨run.stop,chosen⟩::rest

theorem materialize_sound {ctx : Context} {m start : ℕ} {up : Bool} {runs : List Run} {pieces : List Piece}
    (done : materialize ctx m up start runs=some pieces) : RunsChecked ctx m up start pieces := by
  induction runs generalizing start pieces with
  | nil =>
    unfold materialize at done
    split at done
    · next past =>
      have same := Option.some.inj done
      subst pieces
      exact .done past
    · contradiction
  | cons run tail ih =>
    simp only [materialize,bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at done
    obtain ⟨selected,h,rest,hrest,rfl⟩ := done
    exact .next (source_sound h) (ih hrest)

def check (ctx : Context) (m : ℕ) (up : Bool) (runs : List Run) : Bool :=
  match materialize ctx m up ((m+1)*ctx.group.score) runs with
  | none => false
  | some pieces => packed ctx m pieces==ctx.saved.word m up

def checkedColumn {ctx : Context} {m : ℕ} {up : Bool} {runs : List Run}
    (checked : check ctx m up runs=true) : ColumnChecked ctx m up := by
  unfold check at checked
  split at checked
  · contradiction
  · next pieces ready =>
    exact ⟨pieces,materialize_sound ready,beq_iff_eq.mp checked⟩

#print axioms materialize_sound
#print axioms checkedColumn

end
end OppermannP2.HalfTerminalQuadratic.PackedUnitThin
