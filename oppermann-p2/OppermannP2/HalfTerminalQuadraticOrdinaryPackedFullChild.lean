import OppermannP2.HalfTerminalQuadraticOrdinaryPackedChildren

/-! Full-weight high children use one affine packed expression on each selected run. -/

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

def fullChild (ctx : Context) (m s : ℕ) : ℤ :=
  (ctx.previousWeight:ℤ)*ctx.base.pos s +
    linear (Rebate.residual ctx.trim s m-ctx.previousWeight) (ctx.old.hard.pos s) (ctx.old.hard.neg s)

theorem read_le_full_child {ctx : Context} {m s : ℕ} (high : 4 ≤ m) (later : ctx.initial = false) :
    ctx.read m s true ≤ fullChild ctx m s := by
  simp only [Context.read,Rebate.childAt,ite_eq_right (Nat.not_lt.mpr high),later,
    and_self,ite_true,fullChild]
  split
  · refine (min_le_left _ _).trans ?_
    split
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · exact min_le_right _ _
  · split
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · exact min_le_right _ _

def fullChildExpr (ctx : Context) (m baseRegister : ℕ) : Expr :=
  let residual := Expr.sub (.num (33537-(ctx.trim:ℤ)+2*ctx.trim*m)) .coord
  let weight := Expr.num ctx.previousWeight
  .add (.hard weight baseRegister baseRegister 0) (.hard (.sub residual weight) 0 1 0)

theorem full_child_at {ctx : Context} {n m s baseRegister : ℕ} {regs : ℕ → ℕ}
    (base : (digit (regs baseRegister) s:ℤ)=ctx.base.pos s)
    (positive : (digit (regs 0) s:ℤ)=ctx.old.hard.pos s)
    (negative : -(digit (regs 1) s:ℤ)=ctx.old.hard.neg s) :
    unitValue (fun c i => digit (regs c) i) n s (fullChildExpr ctx m baseRegister)=fullChild ctx m s := by
  have residual : 33537-(ctx.trim:ℤ)+2*ctx.trim*m-s = Rebate.residual ctx.trim s m := by
    unfold Rebate.residual
    ring
  simp only [fullChildExpr,fullChild,unitValue,Nat.add_zero,residual,base,positive,negative]
  rw [linear,ite_eq_left (Int.natCast_nonneg _)]

def fullRunsExpr (translation full : Expr) : List (ℕ × ℕ) → Expr
  | [] => translation
  | (first,stop)::rest => .left first translation (.left stop full (fullRunsExpr translation full rest))

private theorem fullRuns_bound {registers : ℕ → ℕ → ℕ} {n s : ℕ} {result : ℤ} {translation full : Expr}
    (translate : result ≤ unitValue registers n s translation) (cover : result ≤ unitValue registers n s full)
    (runs : List (ℕ × ℕ)) : result ≤ unitValue registers n s (fullRunsExpr translation full runs) := by
  induction runs with
  | nil => exact translate
  | cons run rest ih =>
    rcases run with ⟨first,stop⟩
    rw [fullRunsExpr,unitValue]
    split
    · exact translate
    · rw [unitValue]
      split
      · exact cover
      · exact ih

private theorem sparse_bound {ctx : Context} {m s n : ℕ} {up : Bool} {regs : ℕ → ℕ} {expr : Expr}
    {patches : List (ℕ × ℤ)} (checked : checkPatches ctx m up patches = true)
    (ordinary : ctx.read m s up ≤ unitValue (fun c i => digit (regs c) i) n s expr) :
    ctx.read m s up ≤ unitValue (fun c i => digit (regs c) i) n s (patchExpr expr patches) := by
  induction patches with
  | nil => exact ordinary
  | cons h rest ih =>
    obtain ⟨address,word⟩ := h
    obtain ⟨point,tail⟩ := Bool.and_eq_true_iff.mp checked
    rw [patchExpr,unitValue]
    split
    · exact ordinary
    · rw [unitValue]
      split
      · have same : s = address := by omega
        subst s
        exact of_decide_eq_true point
      · exact ih tail

theorem packed_full_child_bound {ctx : Context} {m s n word baseRegister : ℕ} {regs : ℕ → ℕ}
    {runs : List (ℕ × ℕ)} {patches : List (ℕ × ℤ)}
    (checked : checkPatches ctx m true patches = true) (high : 4 ≤ m) (later : ctx.initial = false)
    (live : s < n) (fits : n ≤ 34176) (coordinates : regs 20 = coords)
    (base : (digit (regs baseRegister) s:ℤ)=ctx.base.pos s)
    (positive : (digit (regs 0) s:ℤ)=ctx.old.hard.pos s)
    (negative : -(digit (regs 1) s:ℤ)=ctx.old.hard.neg s)
    (mark : view (regs (slot 3 true)) s = ctx.old.marks 3 s true)
    (evaluated : evaluate n regs
      (patchExpr (fullRunsExpr (translationExpr ctx m true) (fullChildExpr ctx m baseRegister) runs) patches)=some word) :
    ctx.read m s true ≤ view word s := by
  rw [packed_value fits coordinates live evaluated]
  apply sparse_bound checked
  apply fullRuns_bound
  · have moved : unitValue (fun c i => digit (regs c) i) n s (translationExpr ctx m true)=translated ctx m s true := by
      unfold view at mark
      unfold translationExpr translated
      simp only [unitValue,Nat.add_zero,ite_eq_left live,positive,negative,mark]
    rw [moved]
    exact read_le_translated ctx high true
  · rw [full_child_at base positive negative]
    exact read_le_full_child high later

#print axioms read_le_full_child
#print axioms packed_full_child_bound

end OppermannP2.HalfTerminalQuadratic.OrdinaryPackedRuns
