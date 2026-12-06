import OppermannP2.HalfTerminalSharedShiftRuns
import OppermannP2.HalfTerminalSharedRunCover

/-! Same-stage lower-lane translations also have constant drift over an
interval. They require the two demanded marks and one packed comparison. -/

namespace OppermannP2.HalfTerminalQuadratic.Shared.TranslationRuns

open LegendreP2.FiniteSieve LegendreP2.FiniteSieve.SimdWords
open LegendreP2.Joint.Packed (view)
open Packed (Frame)
open private shifted shifted_at slice_view from OppermannP2.HalfTerminalSharedShiftRuns

structure Run where
  span : RunCover.Span
  source : ℕ

private def compare (trim : ℕ) (next : Frame) (run : Run) : Option Bool := do
  let r := run.span
  let candidate ← shifted r.count r.first trim r.lane run.source next r.up
  let dest := ShiftRuns.slice r.first r.count (next.marked r.lane r.up)
  let chosen ← guardedMin r.count candidate dest
  return chosen == candidate

def check (trim : ℕ) (next : Frame) (demand : ℕ → Bool → ℕ) (run : Run) : Bool :=
  let r := run.span
  decide (run.source < r.lane) &&
  RunCover.present (demand run.source r.up) r.first r.count &&
  RunCover.present (demand r.lane r.up) r.first r.count &&
  (compare trim next run).getD false

theorem check_at {trim Q level cap M i : ℕ} {old : TerminalWords}
    {next : Frame} {demand : ℕ → Bool → ℕ} {run : Run}
    {initial : Bool} {base : Table} {g : Group} (live : i < run.span.count)
    (verified : check trim next demand run=true) :
    (MarkOffer.translate run.source).checked trim Q level cap M
      (run.span.first+i) run.span.lane old
      (completeMarks trim g base next.words (fun m s up => (demand m up).testBit s))
      base initial run.span.up g := by
  obtain ⟨⟨⟨prior,source⟩,target⟩,numeric⟩ := by
    simpa only [check,Bool.and_eq_true,decide_eq_true_eq] using verified
  have pass : compare trim next run=some true := by
    cases h : compare trim next run with
    | none => simp [h] at numeric
    | some accepted => simpa [h] using numeric
  simp only [compare,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at pass
  obtain ⟨candidate,ready,chosen,minimum,equal⟩ := pass
  have chosenEq := beq_iff_eq.mp equal
  rw [chosenEq] at minimum
  have cap := min_eq_left_iff.mp (guardedMin_get minimum live).symm
  have bound : view candidate i ≤
      view (ShiftRuns.slice run.span.first run.span.count (next.marked run.span.lane run.span.up)) i := by
    unfold view
    exact sub_le_sub_right (by exact_mod_cast cap) _
  rw [shifted_at live ready,slice_view live] at bound
  refine ⟨prior,?_⟩
  unfold shiftMark
  rw [completeMarks_at (RunCover.present_at live source),completeMarks_at (RunCover.present_at live target)]
  exact bound

theorem witnesses {trim Q level cap M : ℕ} {old : TerminalWords}
    {next : Frame} {demand : ℕ → Bool → ℕ} {runs : List Run}
    {initial : Bool} {base : Table} {g : Group}
    (checks : runs.all (check trim next demand)=true) {r : RunCover.Span} {m s : ℕ} {up : Bool}
    (mem : r∈runs.map Run.span) (here : r.Inside m s up) :
    ∃ offer : MarkOffer, offer.checked trim Q level cap M s m old
      (completeMarks trim g base next.words (fun m s up => (demand m up).testBit s))
      base initial up g := by
  obtain ⟨run,used,rfl⟩ := List.mem_map.mp mem
  rcases here with ⟨rfl,rfl,lo,hi⟩
  have atAddress : run.span.first+(s-run.span.first)=s := by omega
  have live : s-run.span.first<run.span.count := by omega
  refine ⟨.translate run.source,?_⟩
  rw [←atAddress]
  exact check_at live (List.all_eq_true.mp checks run used)

#print axioms check_at
#print axioms witnesses

end OppermannP2.HalfTerminalQuadratic.Shared.TranslationRuns
