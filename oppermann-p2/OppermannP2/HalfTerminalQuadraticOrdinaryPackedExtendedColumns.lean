import OppermannP2.HalfTerminalQuadraticOrdinaryPackedExtended

namespace OppermannP2.HalfTerminalQuadratic.OrdinaryPackedRuns

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (Expr view)
open LegendreP2.Joint.Terminal.Machine (unitValue)
open LegendreP2.FiniteSieve.SimdWords (digit)
open RebatedPackedRuns (Context truncationCheck)
open private recipe_bound from OppermannP2.HalfTerminalQuadraticOrdinaryPackedColumns

set_option Elab.async false
set_option maxRecDepth 65000

def ExtendedInputs.withNeighbor {ctx : Context} {n : ℕ} (input : ExtendedInputs ctx n) (word : ℕ) : ExtendedInputs ctx n where
  toInputs := input.toInputs.withNeighbor word
  extraChild s high up := by
    have different : extraSlot up ≠ 21 := by cases up <;> decide
    simpa only [Inputs.withNeighbor,ite_eq_right different] using input.extraChild s high up

def Recipe.extendedExpr (ctx : Context) (m : ℕ) (up : Bool) : Recipe → Expr
  | .truncation degree => accumulatedWith extendedSlot ctx.group up m degree
  | other => other.expression ctx m up

def Recipe.ExtendedValid (ctx : Context) (n m first stop : ℕ) (up : Bool) : Recipe → Prop
  | .truncation degree => m+degree < 9 ∧ stop-1+degree*ctx.group.score < n ∧
      stop-1+degree*ctx.group.score ≤ terminalHigh ∧ truncationCheck ctx m degree (stop-1) up = true
  | other => other.Valid ctx n m first stop up

instance (ctx : Context) (n m first stop : ℕ) (up : Bool) (recipe : Recipe) :
    Decidable (recipe.ExtendedValid ctx n m first stop up) := by
  cases recipe <;> unfold Recipe.ExtendedValid <;> infer_instance

def extendedRunsExpr (ctx : Context) (m : ℕ) (up : Bool) : List Piece → Expr
  | [] => .num 0
  | one::rest => .left one.stop (one.recipe.extendedExpr ctx m up) (extendedRunsExpr ctx m up rest)

def extendedColumnExpr (ctx : Context) (m : ℕ) (up : Bool) (runs : List Piece) : Expr :=
  .left ((m+1)*ctx.group.score) (.num 0) (extendedRunsExpr ctx m up runs)

def checkExtendedRuns (ctx : Context) (n m : ℕ) (up : Bool) : ℕ → List Piece → Bool
  | first, [] => decide (terminalHigh < first)
  | first, one::rest => decide (first < one.stop ∧ one.recipe.ExtendedValid ctx n m first one.stop up) &&
      checkExtendedRuns ctx n m up one.stop rest

private theorem extended_recipe_bound {ctx : Context} {n m first stop s : ℕ} {up : Bool} {recipe : Recipe}
    (input : ExtendedInputs ctx n) (live : s < n) (physical : s ≤ terminalHigh) (lower : first ≤ s) (upper : s < stop)
    (valid : recipe.ExtendedValid ctx n m first stop up)
    (prior : 0 < m → (next ctx).marks (m-1) s up ≤ view (input.regs 21) s) :
    (next ctx).marks m s up ≤ unitValue (fun c i => digit (input.regs c) i) n s (recipe.extendedExpr ctx m up) := by
  cases recipe with
  | truncation degree =>
    obtain ⟨channels,localFits,physicalFits,checked⟩ := valid
    exact extended_truncation_at input channels (by omega) (by omega) (by omega) checked
  | fallback => exact recipe_bound (m:=m) (up:=up) (recipe:=.fallback) input.toInputs live physical lower upper valid prior
  | neighbor => exact recipe_bound (m:=m) (up:=up) (recipe:=.neighbor) input.toInputs live physical lower upper valid prior
  | quadratic word =>
    exact recipe_bound (m:=m) (up:=up) (recipe:=.quadratic word) input.toInputs live physical lower upper valid prior

private theorem extended_runs_bound {ctx : Context} {n m first s : ℕ} {up : Bool} {runs : List Piece}
    (input : ExtendedInputs ctx n) (live : s < n) (physical : s ≤ terminalHigh) (lower : first ≤ s)
    (valid : checkExtendedRuns ctx n m up first runs = true)
    (prior : 0 < m → (next ctx).marks (m-1) s up ≤ view (input.regs 21) s) :
    (next ctx).marks m s up ≤ unitValue (fun c i => digit (input.regs c) i) n s (extendedRunsExpr ctx m up runs) := by
  induction runs generalizing first with
  | nil => exact False.elim (by have ends := of_decide_eq_true valid; omega)
  | cons piece rest ih =>
    obtain ⟨pieceValid,tailValid⟩ := Bool.and_eq_true_iff.mp valid
    rw [extendedRunsExpr,unitValue]
    split
    · exact extended_recipe_bound input live physical lower ‹s < piece.stop› (of_decide_eq_true pieceValid).2 prior
    · exact ih (Nat.le_of_not_gt ‹¬s < piece.stop›) tailValid

def checkExtendedColumn {ctx : Context} {n : ℕ} (input : ExtendedInputs ctx n) (m : ℕ) (up : Bool)
    (runs : List Piece) (word : ℕ) : Prop :=
  checkExtendedRuns ctx n m up ((m+1)*ctx.group.score) runs = true ∧
    evaluate n input.regs (extendedColumnExpr ctx m up runs)=some word

theorem extended_column_bound {ctx : Context} {n m s word : ℕ} {up : Bool} {runs : List Piece}
    {input : ExtendedInputs ctx n} (checked : checkExtendedColumn input m up runs word)
    (live : s < n) (physical : s ≤ terminalHigh) (active : (m+1)*ctx.group.score ≤ s)
    (prior : 0 < m → (next ctx).marks (m-1) s up ≤ view (input.regs 21) s) :
    (next ctx).marks m s up ≤ view word s := by
  rw [evaluation_at input.toInputs live checked.2]
  simp only [extendedColumnExpr,unitValue,ite_eq_right (not_lt_of_ge active)]
  exact extended_runs_bound input live physical active checked.1 prior

theorem extended_marks_of_columns {ctx : Context} {n : ℕ} (input : ExtendedInputs ctx n)
    {word neighbor : ℕ → Bool → ℕ} {runs : ℕ → Bool → List Piece}
    (prior : ∀ m, 0 < m → ∀ up, neighbor m up = word (m-1) up)
    (columns : ∀ m < 4, ∀ up, checkExtendedColumn (input.withNeighbor (neighbor m up)) m up (runs m up) (word m up))
    {m s : ℕ} (small : m < 4) (live : s < n) (physical : s ≤ terminalHigh)
    (active : (m+1)*ctx.group.score ≤ s) (up : Bool) : (next ctx).marks m s up ≤ view (word m up) s := by
  induction m with
  | zero => exact extended_column_bound (columns 0 small up) live physical active (by omega)
  | succ m ih =>
    apply extended_column_bound (columns (m+1) small up) live physical active
    intro _
    change (next ctx).marks m s up ≤ view (neighbor (m+1) up) s
    rw [prior (m+1) (Nat.succ_pos _) up]
    exact ih (by omega) ((Nat.mul_le_mul_right ctx.group.score (Nat.le_succ (m+1))).trans active)

#print axioms extended_marks_of_columns

end OppermannP2.HalfTerminalQuadratic.OrdinaryPackedRuns
