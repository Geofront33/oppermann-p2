import OppermannP2.HalfTerminalFiveRefinedLayout
import OppermannP2.HalfTerminalQuadraticHard

/-! Certify the ordinary hard columns of a shared finite-sieve checkpoint. -/

namespace OppermannP2.HalfTerminalQuadratic.Shared.HardColumns

open LegendreP2 FiniteSieve
open FiniteSieve.Packed (Pair)
open HalfTerminalFive.RefinedImplicit (layoutGroup layout_group_score)

abbrev table := Simd.wordTable Simd.words

def update (i : ℕ) (before : Pair) : Option Pair :=
  Simd.stage HardReplay.ops terminalHigh (layoutGroup i) before

theorem update_agrees {i : ℕ} {before after : Pair} (checked : update i before=some after) :
    Simd.Agrees Simd.words terminalHigh (step Grid.Q terminalHigh (layoutGroup i) (table before)) after := by
  have positive : 0 < (layoutGroup i).score := by
    rw [layout_group_score]
    exact (by decide : 0<HalfTerminalFive.Layout.level 0).trans_le
      (HalfTerminalFive.Layout.level_mono (Nat.zero_le _))
  rw [update,HardReplay.ops_eq,Simd.leanWords_eq] at checked
  exact Simd.stage_agrees Simd.words_correct positive (fun _ _ => ⟨rfl,rfl⟩) checked

theorem update_at {i s : ℕ} {before after : Pair} (checked : update i before=some after)
    (valid : s ≤ terminalHigh) :
    (step Grid.Q terminalHigh (layoutGroup i) (table before)).pos s = (table after).pos s ∧
      (step Grid.Q terminalHigh (layoutGroup i) (table before)).neg s = (table after).neg s :=
  update_agrees checked s valid

theorem update_bound {i s : ℕ} {before after : Pair} (checked : update i before=some after)
    (valid : s ≤ terminalHigh) :
    (step Grid.Q terminalHigh (layoutGroup i) (table before)).pos s ≤ (table after).pos s ∧
      (step Grid.Q terminalHigh (layoutGroup i) (table before)).neg s ≤ (table after).neg s :=
  ⟨(update_at checked valid).1.le,(update_at checked valid).2.le⟩

def Verified (stage : ℕ) (base : Pair) : List Pair → Prop
  | [] => True
  | next::rest => update stage base=some next ∧ Verified (stage+1) next rest

theorem Verified.at {stage off : ℕ} {base : Pair} {rest : List Pair}
    (proof : Verified stage base rest) (live : off < rest.length) :
    update (stage+off) ((base::rest)[off]?.getD ⟨0,0⟩) = some ((base::rest)[off+1]?.getD ⟨0,0⟩) := by
  induction rest generalizing stage off base with
  | nil => simp at live
  | cons first rest ih =>
    obtain ⟨current,later⟩ := proof
    cases off with
    | zero => simpa using current
    | succ off =>
      have future := ih later (by simpa using live : off < rest.length)
      have band : stage+1+off=stage+(off+1) := by omega
      simpa only [List.getElem?_cons_succ,band] using future

#print axioms update_at
#print axioms Verified.at

end OppermannP2.HalfTerminalQuadratic.Shared.HardColumns
