import OppermannP2.HalfTerminalQuadraticPackedUnitBatch
import OppermannP2.HalfTerminalQuadraticPackedRegisterAgreement

/-! Transport checked candidate pieces to a stage that has since built later columns. -/

namespace OppermannP2.HalfTerminalQuadratic.PackedUnitBatch

open LegendreP2.FiniteSieve
open LegendreP2.FiniteSieve.Packed (Pair)
open LegendreP2.Joint.Packed (Expr)
open PackedUnitPrograms (Context)
open PackedUnitStage (compile Piece)
open PackedUnitThin (Run Recipe)
open PackedCache (registers InputsAgree)
open PackedProgram (slot)
open private child layer from OppermannP2.HalfTerminalQuadraticPackedUnitPrograms

set_option Elab.async false
set_option maxRecDepth 3500
noncomputable section

private def noSavedMarks (e : Expr) : Prop :=
  ∀ c∈registers e,c < 24 ∨ 40 ≤ c

private theorem ordinaryChild (weight m shift : ℕ) (up : Bool) :
    noSavedMarks (child weight m shift up) := by
  by_cases kept : m < 4
  · interval_cases m <;> cases up <;> simp [noSavedMarks,child,slot,registers]
  · cases up <;> simp [noSavedMarks,child,kept,slot,registers,PackedUnitPrograms.residual]

private theorem ordinaryLayer (g : Group) (weight m k : ℕ) (up : Bool) :
    noSavedMarks (layer g weight m k up) := by
  unfold layer
  split <;> exact ordinaryChild _ _ _ _

private theorem ordinaryAccumulated (g : Group) (weight m j : ℕ) (up : Bool) :
    noSavedMarks (PackedUnitPrograms.accumulated g weight m up j) := by
  induction j with
  | zero => exact ordinaryLayer _ _ _ _ _
  | succ j previous =>
    intro c hc
    simp only [PackedUnitPrograms.accumulated,registers,List.mem_append] at hc
    exact hc.elim (previous c) (ordinaryLayer _ _ _ _ _ c)

private theorem ordinaryTruncation (g : Group) (weight m j : ℕ) (up : Bool) :
    noSavedMarks (PackedUnitPrograms.truncation g weight m j up) := by
  intro c hc
  simp only [PackedUnitPrograms.truncation,registers,List.mem_append] at hc
  rcases hc with earlier | correction
  · exact ordinaryAccumulated _ _ _ _ _ c earlier
  · unfold PackedUnitPrograms.correction at correction
    split at correction
    · simp only [registers,PackedUnitPrograms.residual,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at correction
      rcases correction with rfl | rfl | rfl <;> omega
    · contradiction

private theorem ordinaryFallback (g : Group) (m : ℕ) (up : Bool) :
    noSavedMarks (PackedUnitPrograms.fallback g m up) := by
  cases up <;> simp [noSavedMarks,PackedUnitPrograms.fallback,PackedUnitPrograms.residual,registers]

private theorem ordinaryRegisters (p : Program) (before a b : PackedStage)
    (same : a.hard=b.hard) {c : ℕ} (ordinary : c < 24 ∨ 40 ≤ c) :
    (p.context before a).regs c=(p.context before b).regs c := by
  rcases ordinary with early | late
  · simp only [Context.regs,ite_eq_right (by omega : ¬40 ≤ c),ite_eq_right (by omega : ¬24 ≤ c),
      Program.context,same]
  · simp only [Context.regs,ite_eq_left late,Program.context]

private theorem neighborRegisters {p : Program} {before a b : PackedStage} {m : ℕ}
    (small : m < 4) (positive : 0 < m) (prior : a.channel (m-1)=b.channel (m-1)) (up : Bool) :
    (p.context before a).regs (24+2*(m-1)+(if up then 0 else 1))=
      (p.context before b).regs (24+2*(m-1)+(if up then 0 else 1)) := by
  interval_cases m <;> cases up
  · exact congrArg Pair.b prior
  · exact congrArg Pair.a prior
  · exact congrArg Pair.b prior
  · exact congrArg Pair.a prior
  · exact congrArg Pair.b prior
  · exact congrArg Pair.a prior

private theorem evalUnchanged {p : Program} {before a b : PackedStage} {e : Expr}
    (kept : InputsAgree (p.context before a).regs (p.context before b).regs e) :
    (p.context before a).evaluate e=(p.context before b).evaluate e :=
  PackedCache.evaluateShared_congr kept _ _

theorem selectedSource_saved {p : Program} {before a b : PackedStage} {m start stop : ℕ} {up : Bool}
    (small : m < 4) (same : a.hard=b.hard) (prior : 0 < m → a.channel (m-1)=b.channel (m-1))
    (recipe : Recipe) :
    PackedUnitThin.selectedSource (p.context before a) m up start stop recipe =
      PackedUnitThin.selectedSource (p.context before b) m up start stop recipe := by
  let x := p.context before a
  let y := p.context before b
  have ordinary (e : Expr) (uses : noSavedMarks e) : x.evaluate e=y.evaluate e :=
    evalUnchanged (fun c hc => ordinaryRegisters p before a b same (uses c hc))
  have lazyEq {source : PackedUnitStage.Source}
      (uses : noSavedMarks (compile x m up source)) :
      x.evaluate (compile x m up source)=y.evaluate (compile y m up source) :=
    ordinary _ uses
  cases recipe with
  | truncation j =>
    have read := lazyEq (source:=.truncation j 0) (by
      simpa only [compile,noSavedMarks,registers,List.nil_append,List.append_nil] using
        ordinaryTruncation x.group x.previousWeight m j up)
    change PackedUnitThin.selectedSource x m up start stop (.truncation j)=
      PackedUnitThin.selectedSource y m up start stop (.truncation j)
    simp only [PackedUnitThin.selectedSource,read]
    by_cases h : PackedUnitStage.Endpoint y.group m j stop up ∧ PackedUnitPrograms.CorrectionChecked y j
    · have hx : PackedUnitStage.Endpoint x.group m j stop up ∧ PackedUnitPrograms.CorrectionChecked x j := h
      simp only [ite_eq_left h,ite_eq_left hx]
    · have hx : ¬(PackedUnitStage.Endpoint x.group m j stop up ∧ PackedUnitPrograms.CorrectionChecked x j) := h
      simp only [ite_eq_right h,ite_eq_right hx]
  | fallback =>
    have read := lazyEq (source:=.fallback 0) (by
      simpa only [compile,noSavedMarks,registers,List.nil_append,List.append_nil] using
        ordinaryFallback x.group m up)
    change PackedUnitThin.selectedSource x m up start stop .fallback=
      PackedUnitThin.selectedSource y m up start stop .fallback
    simp only [PackedUnitThin.selectedSource,read]
  | neighbor =>
    change PackedUnitThin.selectedSource x m up start stop .neighbor=
      PackedUnitThin.selectedSource y m up start stop .neighbor
    by_cases positive : 0 < m
    · have read : x.evaluate (compile x m up (.neighbor 0))=y.evaluate (compile y m up (.neighbor 0)) := by
        apply evalUnchanged
        intro c member
        simp only [compile,registers,PackedUnitPrograms.neighbor,List.nil_append,List.append_nil,List.mem_append,
          List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl | rfl | rfl
        · exact neighborRegisters small positive (prior positive) up
        · exact ordinaryRegisters p before a b same (Or.inl (by decide))
        · exact ordinaryRegisters p before a b same (Or.inl (by decide))
      simp only [PackedUnitThin.selectedSource,ite_eq_left positive,read]
    · simp only [PackedUnitThin.selectedSource,ite_eq_right positive]
  | corner => rfl

theorem materialize_saved {p : Program} {before a b : PackedStage} {m start : ℕ} {up : Bool}
    (small : m < 4) (same : a.hard=b.hard) (prior : 0 < m → a.channel (m-1)=b.channel (m-1))
    (runs : List Run) :
    PackedUnitThin.materialize (p.context before a) m up start runs =
      PackedUnitThin.materialize (p.context before b) m up start runs := by
  induction runs generalizing start with
  | nil => rfl
  | cons run rest ih =>
    simp only [PackedUnitThin.materialize,selectedSource_saved small same prior,ih]

#print axioms materialize_saved

end
end OppermannP2.HalfTerminalQuadratic.PackedUnitBatch
