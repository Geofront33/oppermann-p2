import OppermannP2.HalfTerminalQuadraticPackedHard
import Batteries.Tactic.OpenPrivate

/-! The hard-sieve recurrence depends only on the retained suffix. -/

namespace OppermannP2.HalfTerminalQuadratic

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.FiniteSieve.Packed (Pair)
open private stepAt from OppermannP2.HalfTerminalQuadraticPackedHard

set_option Elab.async false

def tableSuffix (offset : ℕ) (t : Table) : Table :=
  ⟨fun i => t.pos (offset+i),fun i => t.neg (offset+i)⟩

private theorem atSign_suffix (offset : ℕ) (t : Table) (sign : Bool) (i : ℕ) :
    (tableSuffix offset t).atSign sign i = t.atSign sign (offset+i) := by
  cases sign <;> rfl

private theorem scan_suffix (Q : ℕ) (g : Group) (t : Table) (sign : Bool) (offset i j : ℕ) :
    scan Q g (tableSuffix offset t) sign i j=scan Q g t sign (offset+i) j := by
  induction j with
  | zero => cases sign <;> rfl
  | succ j ih =>
    simp only [scan,ih,atSign_suffix,Nat.add_assoc]

private theorem best_suffix (Q span : ℕ) (g : Group) (t : Table) (sign : Bool) (offset i : ℕ) :
    best Q span g (tableSuffix offset t) sign i=best Q (offset+span) g t sign (offset+i) := by
  unfold best
  rw [Nat.add_sub_add_left]
  by_cases empty : g.size=0
  · simp only [ite_eq_left empty,atSign_suffix]
  · simp only [ite_eq_right empty,scan_suffix]

theorem hard_step_suffix_read (Q span offset : ℕ) (g : Group) (t : Table)
    {i : ℕ} (live : i≤span) :
    (step Q span g (tableSuffix offset t)).pos i=(step Q (offset+span) g t).pos (offset+i) ∧
    (step Q span g (tableSuffix offset t)).neg i=(step Q (offset+span) g t).neg (offset+i) := by
  obtain ⟨beforePos,beforeNeg⟩ := stepAt Q span g (tableSuffix offset t) live
  obtain ⟨afterPos,afterNeg⟩ := stepAt Q (offset+span) g t (Nat.add_le_add_left live offset)
  rw [beforePos,beforeNeg,afterPos,afterNeg,best_suffix,best_suffix]
  exact ⟨rfl,rfl⟩

theorem unitHardStage_suffix_agrees {ops : Simd.Ops} (correct : Simd.Correct ops)
    {g : Group} (positive : 0 < g.score) {span offset : ℕ}
    {t : Table} {before result : Pair}
    (known : Simd.Agrees ops span (tableSuffix offset t) before)
    (checked : Simd.stage ops span g before=some result) :
    Simd.Agrees ops span (tableSuffix offset (step Grid.Q (offset+span) g t)) result := by
  have updated := Simd.stage_agrees correct positive known checked
  intro i live
  obtain ⟨pos,neg⟩ := hard_step_suffix_read Grid.Q span offset g t live
  change (step Grid.Q (offset+span) g t).pos (offset+i)=_ ∧
    (step Grid.Q (offset+span) g t).neg (offset+i)=_
  rw [←pos,←neg]
  exact updated i live

theorem evenHardStage_suffix_agrees {ops : Simd.Ops} (correct : Simd.Correct ops)
    {g : Group} (even : 2∣g.score) (positive : 0<g.score)
    {half offset : ℕ} {t : Table} {before result : Pair}
    (known : Simd.Agrees ops half (evenColumns (tableSuffix (2*offset) t)) before)
    (checked : evenHardStage ops half g before=some result) :
    Simd.Agrees ops half
      (evenColumns (tableSuffix (2*offset) (step Grid.Q (2*(offset+half)+1) g t))) result := by
  have agrees := evenHardStage_agrees correct even positive
    (top:=2*half+1) rfl known checked
  intro i live
  have fit : 2*i≤2*half+1 := by omega
  obtain ⟨pos,neg⟩ := hard_step_suffix_read Grid.Q (2*half+1) (2*offset) g t fit
  have top : 2*offset+(2*half+1)=2*(offset+half)+1 := by omega
  rw [top] at pos neg
  have ⟨priorPos,priorNeg⟩ := agrees i live
  exact ⟨pos.symm.trans priorPos,neg.symm.trans priorNeg⟩

#print axioms hard_step_suffix_read
#print axioms unitHardStage_suffix_agrees
#print axioms evenHardStage_suffix_agrees

end OppermannP2.HalfTerminalQuadratic
