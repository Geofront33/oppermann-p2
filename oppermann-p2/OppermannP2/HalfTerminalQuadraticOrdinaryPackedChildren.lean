import OppermannP2.HalfTerminalQuadraticOrdinaryPackedColumns

/-! A translated high child can be improved by a sparse list of individually checked offers. -/

namespace OppermannP2.HalfTerminalQuadratic.OrdinaryPackedRuns

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint (linear)
open LegendreP2.Joint.Packed (Expr view)
open LegendreP2.Joint.Terminal.Machine (coords unitValue)
open LegendreP2.FiniteSieve.SimdWords (digit)
open RebatedPackedRuns (Context)
open PackedProgram (slot)
open private packed_value from OppermannP2.HalfTerminalQuadraticRebatedPackedRuns

set_option Elab.async false
set_option maxRecDepth 45000

def translated (ctx : Context) (m s : ℕ) (up : Bool) : ℤ :=
  let drift : ℤ := 2*ctx.trim*((m:ℤ)-3)
  ctx.old.marks 3 s up+linear (if up then drift else -drift) (ctx.old.hard.pos s) (ctx.old.hard.neg s)

theorem read_le_translated (ctx : Context) {m s : ℕ} (high : 4 ≤ m) (up : Bool) :
    ctx.read m s up ≤ translated ctx m s up := by
  have drift : Rebate.residual ctx.trim s m - Rebate.residual ctx.trim s 3 = 2*ctx.trim*((m:ℤ)-3) := by
    unfold Rebate.residual
    ring
  simp only [Context.read,Rebate.childAt,ite_eq_right (Nat.not_lt.mpr high),drift,translated]
  split
  · split
    · apply (min_le_left _ _).trans
      split <;> first | apply (min_le_left _ _).trans (min_le_left _ _) | exact min_le_left _ _
    · split <;> first | apply (min_le_left _ _).trans (min_le_left _ _) | exact min_le_left _ _
  · exact le_rfl

def translationExpr (ctx : Context) (m : ℕ) (up : Bool) : Expr :=
  let drift : ℤ := 2*ctx.trim*((m:ℤ)-3)
  .add (.get (slot 3 up) 0) (.hard (.num (if up then drift else -drift)) 0 1 0)

def patchExpr (translation : Expr) : List (ℕ × ℤ) → Expr
  | [] => translation
  | (s,word)::rest => .left s translation (.left (s+1) (.num word) (patchExpr translation rest))

def checkPatches (ctx : Context) (m : ℕ) (up : Bool) (patches : List (ℕ × ℤ)) : Bool :=
  patches.all (fun (s,word) => decide (ctx.read m s up ≤ word))

private theorem patch_bound {ctx : Context} {m s n : ℕ} {up : Bool} {regs : ℕ → ℕ} {patches : List (ℕ × ℤ)}
    (checked : checkPatches ctx m up patches=true)
    (ordinary : ctx.read m s up ≤ unitValue (fun c i => digit (regs c) i) n s (translationExpr ctx m up)) :
    ctx.read m s up ≤ unitValue (fun c i => digit (regs c) i) n s (patchExpr (translationExpr ctx m up) patches) := by
  induction patches with
  | nil => exact ordinary
  | cons h tail ih =>
    obtain ⟨address,word⟩ := h
    obtain ⟨atPoint,remaining⟩ := Bool.and_eq_true_iff.mp checked
    rw [patchExpr,unitValue]
    split
    · exact ordinary
    · rw [unitValue]
      split
      · have same : s=address := by omega
        subst s
        exact of_decide_eq_true atPoint
      · exact ih remaining

theorem packed_child_bound {ctx : Context} {m s n word : ℕ} {up : Bool} {regs : ℕ → ℕ} {patches : List (ℕ × ℤ)}
    (check : checkPatches ctx m up patches=true) (high : 4 ≤ m) (live : s < n) (fits : n ≤ 34176)
    (coordinates : regs 20=coords) (positive : (digit (regs 0) s:ℤ)=ctx.old.hard.pos s)
    (negative : -(digit (regs 1) s:ℤ)=ctx.old.hard.neg s)
    (mark : view (regs (slot 3 up)) s=ctx.old.marks 3 s up)
    (evaluated : evaluate n regs (patchExpr (translationExpr ctx m up) patches)=some word) :
    ctx.read m s up ≤ view word s := by
  rw [packed_value fits coordinates live evaluated]
  apply patch_bound check
  have same : unitValue (fun c i => digit (regs c) i) n s (translationExpr ctx m up)=translated ctx m s up := by
    unfold translationExpr translated
    unfold view at mark
    simp only [unitValue,Nat.add_zero,ite_eq_left live,positive,negative,mark]
  rw [same]
  exact read_le_translated ctx high up

#print axioms read_le_translated
#print axioms packed_child_bound

end OppermannP2.HalfTerminalQuadratic.OrdinaryPackedRuns
