import OppermannP2.HalfTerminalQuadraticLateMarkedLanes
import OppermannP2.HalfTerminalQuadraticOrdinaryPlanPackedMarks

/-! A late transition checks the four stored residuals directly. -/

namespace OppermannP2.HalfTerminalQuadratic.OrdinaryPackedRuns

open Finset LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint (linear)
open LegendreP2.Joint.Direct25 (term)
open LegendreP2.Joint.Packed (view)
open LegendreP2.Joint.Terminal.Machine (coords unitValue)
open SimdWords (digit)
open PackedProgram (slot)
open PackedUnitTruncation (accumulated accumulated_terms)
open RebatedPackedRuns (Context truncationCheck fallbackExpr neighborExpr)
open private truncation_sound packed_value from OppermannP2.HalfTerminalQuadraticRebatedPackedRuns
open private offers fallback le_local from OppermannP2.HalfTerminalQuadraticOrdinaryPackedRuns
open private unchargedTruncations fold_min_le fold_min_le_start from OppermannP2.HalfTerminalQuadraticSimpleRebate
open private addterm_mono from OppermannP2.HalfTerminalQuadraticPackedStage

set_option Elab.async false
set_option maxRecDepth 45000

structure LateInputs (ctx : Context) (n : ℕ) where
  regs : ℕ → ℕ
  size : n ≤ 34176
  coords_eq : regs 20 = coords
  basePos : ∀ s ≤ terminalHigh, (digit (regs 0) s : ℤ) = ctx.base.pos s
  hardPos : ∀ s ≤ terminalHigh, (digit (regs 2) s : ℤ) = (hard ctx).pos s
  hardNeg : ∀ s ≤ terminalHigh, -(digit (regs 3) s : ℤ) = (hard ctx).neg s
  child : ∀ m < 4, ∀ s ≤ terminalHigh, ∀ up, ctx.read m s up ≤ view (regs (slot m up)) s

def LateInputs.withNeighbor {ctx : Context} {n : ℕ} (input : LateInputs ctx n) (word : ℕ) : LateInputs ctx n where
  regs c := if c=21 then word else input.regs c
  size := input.size
  coords_eq := by simpa using input.coords_eq
  basePos s live := by simpa using input.basePos s live
  hardPos s live := by simpa using input.hardPos s live
  hardNeg s live := by simpa using input.hardNeg s live
  child m small s live up := by
    have keep : slot m up ≠ 21 := by cases up <;> simp [slot] <;> omega
    simpa only [ite_eq_right keep] using input.child m small s live up

private theorem late_truncation_at {ctx : Context} {n m j s last : ℕ} {up : Bool}
    (input : LateInputs ctx n) (channels : m+j<4) (space : s+j*ctx.group.score<n)
    (physical : s+j*ctx.group.score ≤ terminalHigh)
    (ordered : s≤last) (checked : truncationCheck ctx m j last up=true) :
    (next ctx).marks m s up ≤ unitValue (fun c i => digit (input.regs c) i) n s (accumulated ctx.group up m j) := by
  obtain ⟨valid,correction⟩ := truncation_sound ordered checked
  let values (k : ℕ) := view (input.regs (slot (m+k) (flip up k))) (s+k*ctx.group.score)
  let children (k : ℕ) := ctx.read (m+k) (s+k*ctx.group.score) (flip up k)
  rw [accumulated_terms (value:=values) (fun _ _ => rfl) space]
  have terms : (∑ k ∈ range (j+1), term Grid.Q ctx.group children k) ≤
      ∑ k ∈ range (j+1), term Grid.Q ctx.group values k := by
    have child (k : ℕ) (hk : k ≤ j) : children k ≤ values k :=
      input.child _ (by omega) _ ((Nat.add_le_add_left (Nat.mul_le_mul_right ctx.group.score hk) s).trans physical) _
    apply sum_le_sum
    intro k used
    have within := Nat.lt_succ_iff.mp (mem_range.mp used)
    unfold term
    split
    · exact child 0 (Nat.zero_le _)
    · exact addterm_mono Grid.Q (by decide) ctx.group k (child k within)
  have residual (small : j<ctx.group.size) :
      ((j+1:ℕ):ℤ)*(ctx.group.score-2*ctx.trim:ℕ) ≤ Rebate.residual ctx.trim s m := by
    have atEnd := (of_decide_eq_true checked).2.2 small
    have monotone : Rebate.residual ctx.trim last m ≤ Rebate.residual ctx.trim s m := by
      unfold Rebate.residual
      omega
    exact atEnd.trans monotone
  have member : Rebate.truncated ctx.trim ctx.old ctx.base ctx.initial up Grid.Q ctx.previousWeight s m j ctx.group
      (Rebate.correction ctx.trim ctx.old Grid.Q s m j ctx.group) ∈ offers ctx m s up := by
    apply List.mem_append_left
    unfold unchargedTruncations
    exact List.mem_map.mpr ⟨j,List.mem_filter.mpr
      ⟨List.mem_range.mpr (Nat.lt_succ_of_le valid.1), Bool.and_eq_true_iff.mpr
        ⟨decide_eq_true valid, decide_eq_true (fun h => not_lt_of_ge (residual h.1) h.2)⟩⟩,rfl⟩
  refine le_local.trans ((fold_min_le (List.mem_cons_of_mem _ member)).trans ?_)
  simpa only [Rebate.truncated,correction,add_zero,children,Context.read] using terms

private theorem late_recipe_bound {ctx : Context} {n m first stop s : ℕ} {up : Bool} {recipe : Recipe}
    (input : LateInputs ctx n) (late : terminalHigh < 5*ctx.group.score)
    (live : s < n) (physical : s ≤ terminalHigh) (active : (m+1)*ctx.group.score ≤ s)
    (lower : first ≤ s) (upper : s < stop) (valid : recipe.Valid ctx n m first stop up)
    (prior : 0 < m → (next ctx).marks (m-1) s up ≤ view (input.regs 21) s) :
    (next ctx).marks m s up ≤ unitValue (fun c i => digit (input.regs c) i) n s (recipe.expression ctx m up) := by
  cases recipe with
  | fallback =>
    have residual : 33537-(ctx.trim:ℤ)+2*ctx.trim*m-s=Rebate.residual ctx.trim s m := by
      unfold Rebate.residual
      ring
    have value : unitValue (fun c i => digit (input.regs c) i) n s (fallbackExpr ctx m up)=fallback ctx m s up := by
      cases up
      · simp only [fallbackExpr,fallback,Rebate.fallbackAt,Bool.false_eq_true,ite_false,unitValue,Nat.add_zero,
          residual,zero_sub,input.hardPos s physical,input.hardNeg s physical]
      · simp only [fallbackExpr,fallback,Rebate.fallbackAt,ite_true,unitValue,Nat.add_zero,residual,input.basePos s physical,
          input.hardPos s physical,input.hardNeg s physical]
        rw [linear,ite_eq_left (Int.natCast_nonneg _)]
    rw [Recipe.expression,value]
    exact le_local.trans (fold_min_le_start _ _)
  | neighbor =>
    cases m with
    | zero => exact False.elim (Nat.lt_irrefl _ valid)
    | succ m =>
      have value : unitValue (fun c i => digit (input.regs c) i) n s (neighborExpr ctx 21 up)=
          Rebate.neighborAt ctx.trim (hard ctx) s (view (input.regs 21) s) up := by
        simp only [neighborExpr,Rebate.neighborAt,unitValue,Nat.add_zero,ite_eq_left live,
          view,input.hardPos s physical,input.hardNeg s physical]
      rw [Recipe.expression,value]
      have earlier := prior (Nat.succ_pos m)
      exact (min_le_right _ _).trans (add_le_add_left earlier _)
  | truncation degree =>
    obtain ⟨_,space,room,checked⟩ := valid
    have lane := late_truncation_lane late active (show s+degree*ctx.group.score ≤ terminalHigh by omega)
    exact late_truncation_at input lane (by omega) (by omega) (by omega) checked
  | quadratic word =>
    obtain ⟨singleton,rfl,residual,degree,bound⟩ := valid
    have same : s=first := by omega
    subst s
    exact (quadratic_bound ⟨residual,degree⟩).trans bound

private theorem late_runs_bound {ctx : Context} {n m first s : ℕ} {up : Bool} {runs : List Piece}
    (input : LateInputs ctx n) (late : terminalHigh < 5*ctx.group.score)
    (live : s < n) (physical : s ≤ terminalHigh) (active : (m+1)*ctx.group.score ≤ s) (lower : first ≤ s)
    (valid : checkRuns ctx n m up first runs = true)
    (prior : 0 < m → (next ctx).marks (m-1) s up ≤ view (input.regs 21) s) :
    (next ctx).marks m s up ≤ unitValue (fun c i => digit (input.regs c) i) n s (runsExpr ctx m up runs) := by
  induction runs generalizing first with
  | nil => exact False.elim (by have ends := of_decide_eq_true valid; omega)
  | cons piece rest ih =>
    obtain ⟨pieceValid,tailValid⟩ := Bool.and_eq_true_iff.mp valid
    rw [runsExpr,unitValue]
    split
    · exact late_recipe_bound input late live physical active lower ‹s < piece.stop› (of_decide_eq_true pieceValid).2 prior
    · exact ih (Nat.le_of_not_gt ‹¬s < piece.stop›) tailValid

def checkLateColumn {ctx : Context} {n : ℕ} (input : LateInputs ctx n) (m : ℕ) (up : Bool)
    (runs : List Piece) (word : ℕ) : Prop :=
  checkRuns ctx n m up ((m+1)*ctx.group.score) runs=true ∧
    evaluate n input.regs (columnExpr ctx m up runs)=some word

/-- The active digits of a checked column agree with the scalar recipe. -/
def LateReadColumn (ctx : Context) (n : ℕ) (regs : ℕ → ℕ) (m : ℕ) (up : Bool)
    (runs : List Piece) (word : ℕ) : Prop :=
  checkRuns ctx n m up ((m+1)*ctx.group.score) runs=true ∧
    ∀ s<n, view word s=unitValue (fun c i => digit (regs c) i) n s (columnExpr ctx m up runs)

theorem checkLateColumn_read {ctx : Context} {n m word : ℕ} {up : Bool} {runs : List Piece}
    {input : LateInputs ctx n} (checked : checkLateColumn input m up runs word) :
    LateReadColumn ctx n input.regs m up runs word :=
  ⟨checked.1, fun _ live => packed_value input.size input.coords_eq live checked.2⟩

private theorem late_column_bound {ctx : Context} {n m s word : ℕ} {up : Bool} {runs : List Piece}
    {input : LateInputs ctx n} (late : terminalHigh < 5*ctx.group.score)
    (checked : LateReadColumn ctx n input.regs m up runs word) (live : s < n)
    (physical : s ≤ terminalHigh) (active : (m+1)*ctx.group.score ≤ s)
    (prior : 0 < m → (next ctx).marks (m-1) s up ≤ view (input.regs 21) s) :
    (next ctx).marks m s up ≤ view word s := by
  rw [checked.2 s live]
  simp only [columnExpr,unitValue,ite_eq_right (not_lt_of_ge active)]
  exact late_runs_bound input late live physical active active checked.1 prior

theorem late_marks_of_reads {ctx : Context} {n : ℕ} (input : LateInputs ctx n)
    (late : terminalHigh < 5*ctx.group.score) {word neighbor : ℕ → Bool → ℕ} {runs : ℕ → Bool → List Piece}
    (prior : ∀ m, 0 < m → ∀ up, neighbor m up = word (m-1) up)
    (columns : ∀ m < 4, ∀ up,
      LateReadColumn ctx n (input.withNeighbor (neighbor m up)).regs m up (runs m up) (word m up))
    {m s : ℕ} (small : m < 4) (live : s < n) (physical : s ≤ terminalHigh)
    (active : (m+1)*ctx.group.score ≤ s) (up : Bool) : (next ctx).marks m s up ≤ view (word m up) s := by
  induction m with
  | zero =>
    exact late_column_bound (input:=input.withNeighbor (neighbor 0 up)) late
      (columns 0 small up) live physical active (by omega)
  | succ m ih =>
    apply late_column_bound (input:=input.withNeighbor (neighbor (m+1) up)) late
      (columns (m+1) small up) live physical active
    intro _
    change (next ctx).marks m s up ≤ view (neighbor (m+1) up) s
    rw [prior (m+1) (Nat.succ_pos _) up]
    exact ih (by omega) ((Nat.mul_le_mul_right ctx.group.score (Nat.le_succ (m+1))).trans active)

theorem late_marks_of_columns {ctx : Context} {n : ℕ} (input : LateInputs ctx n)
    (late : terminalHigh < 5*ctx.group.score) {word neighbor : ℕ → Bool → ℕ} {runs : ℕ → Bool → List Piece}
    (prior : ∀ m, 0 < m → ∀ up, neighbor m up = word (m-1) up)
    (columns : ∀ m < 4, ∀ up, checkLateColumn (input.withNeighbor (neighbor m up)) m up (runs m up) (word m up))
    {m s : ℕ} (small : m < 4) (live : s < n) (physical : s ≤ terminalHigh)
    (active : (m+1)*ctx.group.score ≤ s) (up : Bool) : (next ctx).marks m s up ≤ view (word m up) s :=
  late_marks_of_reads input late prior (fun k kept sign => checkLateColumn_read (columns k kept sign))
    small live physical active up

#print axioms late_marks_of_columns

end OppermannP2.HalfTerminalQuadratic.OrdinaryPackedRuns

namespace OppermannP2.HalfTerminalQuadratic.OrdinaryPlan

open LegendreP2 LegendreP2.FiniteSieve
open PackedProgram (slot)
open RebatedPackedRuns (Context)
open OrdinaryPackedRuns
open private registers_slot from OppermannP2.HalfTerminalQuadraticOrdinaryPackedContinuation

noncomputable section

variable (plan : OrdinaryPlan)

def packedLateInputs {j : ℕ} {previous result : PackedState}
    (hardCheck : Simd.stage HardReplay.ops terminalHigh (plan.group j) previous.hardWords = some result.hardWords) :
    LateInputs (plan.packedContext j previous) packedSize where
  regs := stageRegisters previous result (fun _ _ => 0)
  size := by decide
  coords_eq := rfl
  basePos s live := (HardReplay.page_read HardReplay.pages_checked live).1.symm
  hardPos s live := (plan.packedHard_at (result:=result) hardCheck s live).1.symm
  hardNeg s live := (plan.packedHard_at (result:=result) hardCheck s live).2.symm
  child m small s live up := by
    rw [registers_slot m (small.trans (by decide)) up]
    simp [Context.read,packedContext,Rebate.childAt,small,PackedState.read,saved]

theorem step_of_late_reads_with {j n A lo hi : ℕ} {previous result : PackedState} {runs : ℕ → Bool → List Piece}
    {neighbor : ℕ → Bool → ℕ}
    (late : terminalHigh < 5*(plan.group j).score)
    (hardCheck : Simd.stage HardReplay.ops terminalHigh (plan.group j) previous.hardWords=some result.hardWords)
    (agrees : ∀ m, 0 < m → ∀ up, neighbor m up = result.marks (m-1) up)
    (columns : ∀ m < 4, ∀ up,
      LateReadColumn (plan.packedContext j previous) packedSize
        ((plan.packedLateInputs hardCheck).withNeighbor (neighbor m up)).regs
        m up (runs m up) (result.marks m up))
    (positive : 0 < j) (within : j < plan.count)
    (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n) (scope : hi ≤ 31296)
    (side : A=n^2 ∨ A=n*(n+1)) (prior : plan.State n A lo j previous.read) :
    plan.State n A lo (j+1) result.read := by
  have source := plan.step_sound within band scope side prior (base:=Rebate800Initial.hard) (fun cell => by
    rw [plan.prior_zero,←Rebate800Schedule.priorAt_zero] at cell ⊢
    exact (Rebate800Initial.base_bounds large fits band cell).1)
  unfold State at source ⊢
  rw [←plan.score_succ,show decide (j+1=0)=false by simp] at source ⊢
  have directed : Rebate.Sound 400 Grid.Q n A lo (plan.group j).score false (plan.priorAt 0)
      (plan.markedAt (j+1)) plan.weight (next (plan.packedContext j previous)) := by
    simpa only [next,packedContext,Nat.ne_of_gt positive,decide_false] using source
  refine ⟨?_,?_⟩
  · intro d s cell
    obtain ⟨pos,neg⟩ := plan.packedHard_at hardCheck s cell.live
    change (next (plan.packedContext j previous)).hard.pos s = _ at pos
    change (next (plan.packedContext j previous)).hard.neg s = _ at neg
    simpa only [PackedState.read,saved,pos,neg] using directed.hard cell
  · intro d s m cell small allowed up
    have active := allowed.resolve_left (by decide : ¬false=true)
    have marks := late_marks_of_reads (plan.packedLateInputs hardCheck) late agrees columns small
      (cell.live.trans_lt (by decide)) cell.live active up
    exact (directed.marked cell small allowed up).trans (by exact_mod_cast marks)

theorem step_of_late_columns_with {j n A lo hi : ℕ} {previous result : PackedState} {runs : ℕ → Bool → List Piece}
    {neighbor : ℕ → Bool → ℕ}
    (late : terminalHigh < 5*(plan.group j).score)
    (hardCheck : Simd.stage HardReplay.ops terminalHigh (plan.group j) previous.hardWords=some result.hardWords)
    (agrees : ∀ m, 0 < m → ∀ up, neighbor m up = result.marks (m-1) up)
    (columns : ∀ m < 4, ∀ up,
      checkLateColumn ((plan.packedLateInputs hardCheck).withNeighbor (neighbor m up))
        m up (runs m up) (result.marks m up))
    (positive : 0 < j) (within : j < plan.count)
    (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n) (scope : hi ≤ 31296)
    (side : A=n^2 ∨ A=n*(n+1)) (prior : plan.State n A lo j previous.read) :
    plan.State n A lo (j+1) result.read :=
  plan.step_of_late_reads_with late hardCheck agrees
    (fun k kept sign => checkLateColumn_read (columns k kept sign)) positive within large fits band scope side prior

theorem step_of_late_columns {j n A lo hi : ℕ} {previous result : PackedState} {runs : ℕ → Bool → List Piece}
    (late : terminalHigh < 5*(plan.group j).score)
    (hardCheck : Simd.stage HardReplay.ops terminalHigh (plan.group j) previous.hardWords=some result.hardWords)
    (columns : ∀ m < 4, ∀ up,
      checkLateColumn ((plan.packedLateInputs hardCheck).withNeighbor (result.marks (m-1) up))
        m up (runs m up) (result.marks m up))
    (positive : 0 < j) (within : j < plan.count)
    (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n) (scope : hi ≤ 31296)
    (side : A=n^2 ∨ A=n*(n+1)) (prior : plan.State n A lo j previous.read) :
    plan.State n A lo (j+1) result.read :=
  plan.step_of_late_columns_with late hardCheck (fun _ _ _ => rfl) columns positive within large fits band scope side prior

#print axioms step_of_late_columns

end
end OppermannP2.HalfTerminalQuadratic.OrdinaryPlan
