import OppermannP2.HalfTerminalSharedHardReplayProgram

/-! Recover each ordinary hard update from a certificate for the two ends of a batch. -/

namespace OppermannP2.HalfTerminalQuadratic.Shared.HardColumns

open LegendreP2 FiniteSieve
open FiniteSieve.Packed (Pair)
open HalfTerminalFive.RefinedImplicit (layoutGroup)

def run (start : ℕ) (anchor : Pair) : ℕ → Option Pair
  | 0 => some anchor
  | i+1 => (run start anchor i).bind (update (start+i))

theorem run_add (start n m : ℕ) (anchor : Pair) :
    run start anchor (n+m) = (run start anchor n).bind (fun word => run (start+n) word m) := by
  induction m with
  | zero => cases run start anchor n <;> simp [run]
  | succ m ih =>
    rw [Nat.add_succ,run,ih]
    cases run start anchor n <;> simp [run,Nat.add_assoc]

theorem run_join {start n m : ℕ} {anchor middle endpoint : Pair}
    (first : run start anchor n = some middle) (last : run (start+n) middle m = some endpoint) :
    run start anchor (n+m) = some endpoint := by
  rw [run_add,first]
  exact last

theorem prefix_exists {start n k : ℕ} {anchor endpoint : Pair} (fits : k ≤ n)
    (checked : run start anchor n=some endpoint) : ∃ word, run start anchor k=some word := by
  obtain ⟨tail,rfl⟩ := Nat.exists_eq_add_of_le fits
  rw [run_add] at checked
  obtain ⟨word,earlier,_⟩ := Option.bind_eq_some_iff.mp checked
  exact ⟨word,earlier⟩

def atOffset (start : ℕ) (anchor : Pair) (offset : ℕ) : Pair :=
  (run start anchor offset).getD ⟨0,0⟩

theorem anchored (start : ℕ) (anchor : Pair) : atOffset start anchor 0=anchor := rfl

theorem endpoint_at {start n : ℕ} {anchor endpoint : Pair}
    (checked : run start anchor n=some endpoint) : atOffset start anchor n=endpoint := by
  simp [atOffset,checked]

theorem offset_add {start n : ℕ} {anchor middle : Pair} (checked : run start anchor n=some middle)
    (offset : ℕ) : atOffset start anchor (n+offset)=atOffset (start+n) middle offset := by
  rw [atOffset,run_add,checked]
  rfl

theorem adjacent {start n i : ℕ} {anchor endpoint : Pair}
    (checked : run start anchor n=some endpoint) (before : i<n) :
    update (start+i) (atOffset start anchor i) = some (atOffset start anchor (i+1)) := by
  obtain ⟨old,old_eq⟩ := prefix_exists before.le checked
  obtain ⟨new,new_eq⟩ := prefix_exists (Nat.succ_le_of_lt before) checked
  have real := new_eq
  rw [run,old_eq] at real
  change update (start+i) old = some new at real
  simpa only [atOffset,old_eq,new_eq,Option.getD_some] using real

theorem hard_step_of_endpoint {start n i s : ℕ} {anchor endpoint : Pair}
    (checked : run start anchor n=some endpoint) (before : i<n) (valid : s ≤ terminalHigh) :
    (step Grid.Q terminalHigh (layoutGroup (start+i)) (table (atOffset start anchor i))).pos s =
        (table (atOffset start anchor (i+1))).pos s ∧
      (step Grid.Q terminalHigh (layoutGroup (start+i)) (table (atOffset start anchor i))).neg s =
        (table (atOffset start anchor (i+1))).neg s :=
  update_at (adjacent checked before) valid

open Lean Meta Elab Command in
elab "sharedHardEndpoint%" start:num count:num " from " anchor:term " to " finish:term :
    command => liftTermElabM do
  let start := start.getNat
  let count := count.getNat
  unless 0 < count && start+count≤2708 do throwError "invalid shared hard endpoint span"
  let pair := mkConst ``Pair
  let first ← Term.elabTermAndSynthesize anchor pair
  let last ← Term.elabTermAndSynthesize finish pair
  let lhs := mkApp3 (mkConst ``run) (mkNatLit start) first (mkNatLit count)
  let rhs := mkApp2 (mkConst ``Option.some [.zero]) pair last
  let name := (← getCurrNamespace) ++ `checked
  addDecl (.thmDecl {name,type:=← mkEq lhs rhs,value:=← mkEqRefl rhs,levelParams:=[]})

#print axioms run_join
#print axioms adjacent
#print axioms hard_step_of_endpoint

end OppermannP2.HalfTerminalQuadratic.Shared.HardColumns
