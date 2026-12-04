import OppermannP2.HalfTerminalQuadraticOrdinaryPlan
import OppermannP2.FiniteTerminalHard.Through1600

/-! A packed checkpoint verifies a consecutive block of the hard recurrence
for any certified ordinary plan. The proof uses one scan induction. -/

namespace OppermannP2.HalfTerminalQuadratic.OrdinaryPlan

open LegendreP2 LegendreP2.FiniteSieve
open FiniteSieve.Packed (Pair)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 2500000
attribute [local irreducible] step Rebate.advanceOrdinaryTwo

variable (plan : OrdinaryPlan)

abbrev HardAgrees (base : Table) (j : ℕ) (words : Pair) : Prop :=
  Simd.Agrees Simd.words terminalHigh (plan.replay base j).hard words

theorem packedHard_step {base : Table} {j : ℕ} {before result : Pair}
    (known : plan.HardAgrees base j before)
    (checked : Simd.stage HardReplay.ops terminalHigh (plan.group j) before = some result) :
    plan.HardAgrees base (j+1) result := by
  rw [HardReplay.ops_eq, Simd.leanWords_eq] at checked
  have output := Simd.stage_agrees Simd.words_correct (plan.certified j).score_pos known checked
  intro s live
  obtain ⟨packedPos, packedNeg⟩ := output s live
  obtain ⟨readPos, readNeg⟩ := Rebate.ordinaryHard_at Grid.Q terminalHigh (plan.group j) (plan.replay base j).hard live
  rw [replay]
  simp only [Rebate.advanceOrdinaryTwo, Rebate.advanceWithOffers]
  exact ⟨readPos.symm.trans packedPos, readNeg.symm.trans packedNeg⟩

def hardScan (groups : ℕ → Group) (first : ℕ) (length : ℕ) (input : Pair) : Option Pair :=
  match length with
  | 0 => some input
  | i+1 => (hardScan groups first i input).bind
      (Simd.stage HardReplay.ops terminalHigh (groups (first+i)))

theorem hardScan_join {groups : ℕ → Group} {first n m : ℕ} {before mid result : Pair}
    (left : hardScan groups first n before = some mid)
    (right : hardScan groups (first+n) m mid = some result) :
    hardScan groups first (n+m) before = some result := by
  induction m generalizing result with
  | zero =>
    change some mid = some result at right
    rw [Nat.add_zero, left, right]
  | succ m ih =>
    rw [hardScan, Option.bind_eq_some_iff] at right
    obtain ⟨via, scanned, last⟩ := right
    rw [Nat.add_succ, hardScan, ih scanned]
    simpa [Nat.add_assoc] using last

theorem packedHardScan_sound {base : Table} {first length : ℕ} {before result : Pair}
    (known : plan.HardAgrees base first before)
    (checked : hardScan plan.group first length before = some result) :
    plan.HardAgrees base (first+length) result := by
  induction length generalizing result with
  | zero =>
    change some before = some result at checked
    obtain rfl := Option.some.inj checked
    exact known
  | succ len ih =>
    rw [hardScan, Option.bind_eq_some_iff] at checked
    obtain ⟨mid, scanned, last⟩ := checked
    exact plan.packedHard_step (ih scanned) last

#print axioms packedHardScan_sound

end OppermannP2.HalfTerminalQuadratic.OrdinaryPlan
