import OppermannP2.HalfTerminalQuadraticOrdinaryPackedRuns

/-! Whole marked columns are assembled from certified recipe runs. -/

namespace OppermannP2.HalfTerminalQuadratic.OrdinaryPackedRuns

open LegendreP2 LegendreP2.FiniteSieve
open HalfJoint (hardMass)
open LegendreP2.Joint.Packed (Expr view)
open LegendreP2.Joint.Terminal.Machine (unitValue)
open LegendreP2.FiniteSieve.SimdWords (digit)
open RebatedPackedRuns (Context truncationCheck fallbackExpr neighborExpr)
open PackedUnitTruncation (accumulated)
open PackedProgram (slot)

set_option Elab.async false
set_option maxRecDepth 45000

def Inputs.withNeighbor {ctx : Context} {n : ℕ} (input : Inputs ctx n) (word : ℕ) : Inputs ctx n where
  regs c := if c=21 then word else input.regs c
  size := input.size
  coords_eq := by simpa using input.coords_eq
  basePos s live := by simpa using input.basePos s live
  hardPos s live := by simpa using input.hardPos s live
  hardNeg s live := by simpa using input.hardNeg s live
  child m small s live up := by
    have keep : slot m up ≠ 21 := by cases up <;> simp [slot] <;> omega
    simpa only [ite_eq_right keep] using input.child m small s live up

inductive Recipe where
  | fallback
  | neighbor
  | truncation (degree : ℕ)
  | quadratic (word : ℤ)

structure Piece where
  stop : ℕ
  recipe : Recipe

def Recipe.expression (ctx : Context) (m : ℕ) (up : Bool) : Recipe → Expr
  | .fallback => fallbackExpr ctx m up
  | .neighbor => neighborExpr ctx 21 up
  | .truncation degree => accumulated ctx.group up m degree
  | .quadratic word => .num word

def runsExpr (ctx : Context) (m : ℕ) (up : Bool) : List Piece → Expr
  | [] => .num 0
  | piece::rest => .left piece.stop (piece.recipe.expression ctx m up) (runsExpr ctx m up rest)

def columnExpr (ctx : Context) (m : ℕ) (up : Bool) (runs : List Piece) : Expr :=
  .left ((m+1)*ctx.group.score) (.num 0) (runsExpr ctx m up runs)

def Recipe.Valid (ctx : Context) (n m first stop : ℕ) (up : Bool) : Recipe → Prop
  | .fallback => True
  | .neighbor => 0 < m
  | .truncation degree => m+degree < 8 ∧ stop-1+degree*ctx.group.score < n ∧
      stop-1+degree*ctx.group.score ≤ terminalHigh ∧
      truncationCheck ctx m degree (stop-1) up = true
  | .quadratic word => stop = first+1 ∧ up = true ∧
      ((ctx.group.score-2*ctx.trim:ℕ):ℤ) ≤ Rebate.residual ctx.trim first m ∧
      2 ≤ stageDegree ctx.group first ∧ quadraticValue ctx m first ≤ word

instance (ctx : Context) (n m first stop : ℕ) (up : Bool) (recipe : Recipe) :
    Decidable (recipe.Valid ctx n m first stop up) := by
  cases recipe <;> unfold Recipe.Valid <;> infer_instance

def checkRuns (ctx : Context) (n m : ℕ) (up : Bool) : ℕ → List Piece → Bool
  | first, [] => decide (terminalHigh < first)
  | first, piece::rest => decide (first < piece.stop ∧ piece.recipe.Valid ctx n m first piece.stop up) &&
      checkRuns ctx n m up piece.stop rest

private theorem recipe_bound {ctx : Context} {n m first stop s : ℕ} {up : Bool} {recipe : Recipe}
    (input : Inputs ctx n) (live : s < n) (physical : s ≤ terminalHigh) (lower : first ≤ s) (upper : s < stop)
    (valid : recipe.Valid ctx n m first stop up)
    (prior : 0 < m → (next ctx).marks (m-1) s up ≤ view (input.regs 21) s) :
    (next ctx).marks m s up ≤
      unitValue (fun c i => digit (input.regs c) i) n s (recipe.expression ctx m up) := by
  cases recipe with
  | fallback => exact fallback_at input live physical
  | neighbor =>
    cases m with
    | zero => exact False.elim (Nat.lt_irrefl _ valid)
    | succ m => exact neighbor_at input live physical (prior (Nat.succ_pos _))
  | truncation degree =>
    obtain ⟨channels, space, room, checked⟩ := valid
    exact truncation_at input channels (by omega) (by omega) (by omega) checked
  | quadratic word =>
    obtain ⟨singleton,rfl,residual,degree,bound⟩ := valid
    have same : s=first := by omega
    subst s
    exact (quadratic_bound ⟨residual,degree⟩).trans bound

private theorem runs_bound {ctx : Context} {n m first s : ℕ} {up : Bool} {runs : List Piece}
    (input : Inputs ctx n) (live : s < n) (physical : s ≤ terminalHigh) (lower : first ≤ s)
    (valid : checkRuns ctx n m up first runs = true)
    (prior : 0 < m → (next ctx).marks (m-1) s up ≤ view (input.regs 21) s) :
    (next ctx).marks m s up ≤ unitValue (fun c i => digit (input.regs c) i) n s (runsExpr ctx m up runs) := by
  induction runs generalizing first with
  | nil => exact False.elim (by have ends := of_decide_eq_true valid; omega)
  | cons piece rest ih =>
    obtain ⟨pieceValid,tailValid⟩ := Bool.and_eq_true_iff.mp valid
    rw [runsExpr,unitValue]
    split
    · exact recipe_bound input live physical lower ‹s < piece.stop› (of_decide_eq_true pieceValid).2 prior
    · exact ih (Nat.le_of_not_gt ‹¬s < piece.stop›) tailValid

def checkColumn {ctx : Context} {n : ℕ} (input : Inputs ctx n) (m : ℕ) (up : Bool)
    (runs : List Piece) (word : ℕ) : Prop :=
  checkRuns ctx n m up ((m+1)*ctx.group.score) runs=true ∧
    evaluate n input.regs (columnExpr ctx m up runs)=some word

theorem column_bound {ctx : Context} {n m s word : ℕ} {up : Bool} {runs : List Piece}
    {input : Inputs ctx n} (checked : checkColumn input m up runs word)
    (live : s < n) (physical : s ≤ terminalHigh) (active : (m+1)*ctx.group.score ≤ s)
    (prior : 0 < m → (next ctx).marks (m-1) s up ≤ view (input.regs 21) s) :
    (next ctx).marks m s up ≤ view word s := by
  rw [evaluation_at input live checked.2]
  simp only [columnExpr,unitValue,ite_eq_right (not_lt_of_ge active)]
  exact runs_bound input live physical active checked.1 prior

theorem marks_of_columns_with {ctx : Context} {n : ℕ} (input : Inputs ctx n) {word neighbor : ℕ → Bool → ℕ}
    {runs : ℕ → Bool → List Piece} (prior : ∀ m, 0 < m → ∀ up, neighbor m up=word (m-1) up)
    (columns : ∀ m < 4, ∀ up, checkColumn (input.withNeighbor (neighbor m up)) m up (runs m up) (word m up))
    {m s : ℕ} (small : m < 4) (live : s < n) (physical : s ≤ terminalHigh)
    (active : (m+1)*ctx.group.score ≤ s) (up : Bool) : (next ctx).marks m s up ≤ view (word m up) s := by
  induction m with
  | zero => exact column_bound (columns 0 small up) live physical active (by omega)
  | succ m ih =>
    apply column_bound (columns (m+1) small up) live physical active
    intro _
    change (next ctx).marks m s up ≤ view (neighbor (m+1) up) s
    rw [prior (m+1) (Nat.succ_pos _) up]
    exact ih (by omega) ((Nat.mul_le_mul_right ctx.group.score (Nat.le_succ (m+1))).trans active)

theorem marks_of_columns {ctx : Context} {n : ℕ} (input : Inputs ctx n) {word : ℕ → Bool → ℕ}
    {runs : ℕ → Bool → List Piece}
    (columns : ∀ m < 4, ∀ up, checkColumn (input.withNeighbor (word (m-1) up)) m up (runs m up) (word m up))
    {m s : ℕ} (small : m < 4) (live : s < n) (physical : s ≤ terminalHigh)
    (active : (m+1)*ctx.group.score ≤ s) (up : Bool) : (next ctx).marks m s up ≤ view (word m up) s :=
  marks_of_columns_with input (fun _ _ _ => rfl) columns small live physical active up

def saved (packedHard : Table) (word : ℕ → Bool → ℕ) : TerminalWords :=
  ⟨packedHard,fun m s up => view (word m up) s⟩

theorem sound_of_columns_with {ctx : Context} {n nValues A lo : ℕ} {base marks : Finset ℕ} {w : ℕ → ℝ}
    {packedHard : Table} {word neighbor : ℕ → Bool → ℕ} {runs : ℕ → Bool → List Piece}
    (input : Inputs ctx nValues) (room : terminalHigh < nValues)
    (source : Rebate.Sound ctx.trim Grid.Q n A lo ctx.group.score false base marks w (next ctx))
    (hardFits : ∀ s ≤ terminalHigh, (next ctx).hard.pos s = packedHard.pos s ∧
        (next ctx).hard.neg s = packedHard.neg s)
    (prior : ∀ m, 0 < m → ∀ up, neighbor m up=word (m-1) up)
    (columns : ∀ m < 4, ∀ up, checkColumn (input.withNeighbor (neighbor m up)) m up (runs m up) (word m up)) :
    Rebate.Sound ctx.trim Grid.Q n A lo ctx.group.score false base marks w (saved packedHard word) := by
  refine ⟨?_,?_⟩
  · intro d s cell
    obtain ⟨positive,negative⟩ := hardFits s cell.live
    simpa only [saved,positive,negative] using source.hard cell
  · intro d s m cell small used up
    have active := used.resolve_left (by decide : ¬ false=true)
    have packed := marks_of_columns_with input prior columns small (cell.live.trans_lt room) cell.live active up
    exact (source.marked cell small used up).trans (by exact_mod_cast packed)

theorem sound_of_columns {ctx : Context} {n nValues A lo : ℕ} {base marks : Finset ℕ} {w : ℕ → ℝ}
    {packedHard : Table} {word : ℕ → Bool → ℕ} {runs : ℕ → Bool → List Piece}
    (input : Inputs ctx nValues) (room : terminalHigh < nValues)
    (source : Rebate.Sound ctx.trim Grid.Q n A lo ctx.group.score false base marks w (next ctx))
    (hardFits : ∀ s ≤ terminalHigh, (next ctx).hard.pos s = packedHard.pos s ∧
        (next ctx).hard.neg s = packedHard.neg s)
    (columns : ∀ m < 4, ∀ up, checkColumn (input.withNeighbor (word (m-1) up)) m up (runs m up) (word m up)) :
    Rebate.Sound ctx.trim Grid.Q n A lo ctx.group.score false base marks w (saved packedHard word) :=
  sound_of_columns_with input room source hardFits (fun _ _ _ => rfl) columns

#print axioms column_bound
#print axioms marks_of_columns
#print axioms sound_of_columns

end OppermannP2.HalfTerminalQuadratic.OrdinaryPackedRuns
