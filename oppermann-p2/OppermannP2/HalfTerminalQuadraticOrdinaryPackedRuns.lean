import OppermannP2.HalfTerminalQuadraticRebatedPackedRuns
import OppermannP2.HalfTerminalQuadraticSimpleRebate
import OppermannP2.HalfTerminalQuadraticPackedStage

/-! The ordinary-hard replay checks a uniform marked candidate on each stored run. -/

namespace OppermannP2.HalfTerminalQuadratic.OrdinaryPackedRuns

open Finset LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint (linear)
open LegendreP2.Joint.Direct25 (term)
open LegendreP2.Joint.Packed (view)
open LegendreP2.Joint.Terminal.Machine (coords unitValue)
open LegendreP2.FiniteSieve.SimdWords (digit)
open PackedProgram (slot)
open PackedUnitTruncation (accumulated accumulated_terms)
open RebatedPackedRuns (Context Run assemble materialize truncationCheck fallbackExpr neighborExpr)
open private truncation_sound packed_value from OppermannP2.HalfTerminalQuadraticRebatedPackedRuns
open private unchargedTruncations quadraticTwoOffers fold_min_le fold_min_le_start from OppermannP2.HalfTerminalQuadraticSimpleRebate
open private addterm_mono from OppermannP2.HalfTerminalQuadraticPackedStage

set_option Elab.async false
set_option maxRecDepth 45000

def hard (ctx : Context) : Table :=
  Rebate.ordinaryHard Grid.Q terminalHigh ctx.group ctx.old.hard

def next (ctx : Context) : TerminalWords :=
  Rebate.advanceOrdinaryTwo ctx.trim ctx.old ctx.base ctx.initial Grid.Q ctx.level ctx.previousWeight ctx.hitCap ctx.group

private def offers (ctx : Context) (m s : ℕ) (up : Bool) : List ℤ :=
  unchargedTruncations ctx.trim ctx.old ctx.base ctx.initial up Grid.Q ctx.previousWeight s m ctx.group ++
    quadraticTwoOffers ctx.trim ctx.old ctx.initial up Grid.Q ctx.level s m ctx.hitCap ctx.group

private def fallback (ctx : Context) (m s : ℕ) (up : Bool) : ℤ :=
  Rebate.fallbackAt ctx.trim ctx.base (hard ctx) s m (ctx.group.score-2*ctx.trim) up

private theorem le_local {ctx : Context} {m s : ℕ} {up : Bool} :
    (next ctx).marks m s up ≤ (offers ctx m s up).foldl min (fallback ctx m s up) := by
  cases m
  · exact le_rfl
  · exact min_le_left ..

def evaluate (n : ℕ) := PackedCache.evaluateShared n (Simd.Cache.make n)

structure Inputs (ctx : Context) (n : ℕ) where
  regs : ℕ → ℕ
  size : n ≤ 34176
  coords_eq : regs 20 = coords
  basePos : ∀ s ≤ terminalHigh, (digit (regs 0) s : ℤ) = ctx.base.pos s
  hardPos : ∀ s ≤ terminalHigh, (digit (regs 2) s : ℤ) = (hard ctx).pos s
  hardNeg : ∀ s ≤ terminalHigh, -(digit (regs 3) s : ℤ) = (hard ctx).neg s
  child : ∀ m < 8, ∀ s ≤ terminalHigh, ∀ up, ctx.read m s up ≤ view (regs (slot m up)) s

theorem truncation_at {ctx : Context} {n m j s last : ℕ} {up : Bool}
    (input : Inputs ctx n) (channels : m+j<8) (space : s+j*ctx.group.score<n)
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

theorem fallback_at {ctx : Context} {n m s : ℕ} {up : Bool}
    (input : Inputs ctx n) (_live : s<n) (physical : s≤terminalHigh) :
    (next ctx).marks m s up ≤ unitValue (fun c i => digit (input.regs c) i) n s (fallbackExpr ctx m up) := by
  have residual : 33537-(ctx.trim:ℤ)+2*ctx.trim*m-s=Rebate.residual ctx.trim s m := by
    unfold Rebate.residual
    ring
  have exactValue : unitValue (fun c i => digit (input.regs c) i) n s (fallbackExpr ctx m up)=fallback ctx m s up := by
    cases up
    · simp only [fallbackExpr,fallback,Rebate.fallbackAt,Bool.false_eq_true,ite_false,unitValue,Nat.add_zero,
        residual,zero_sub,input.hardPos s physical,input.hardNeg s physical]
    · simp only [fallbackExpr,fallback,Rebate.fallbackAt,ite_true,unitValue,Nat.add_zero,residual,input.basePos s physical,
        input.hardPos s physical,input.hardNeg s physical]
      rw [linear,ite_eq_left (Int.natCast_nonneg _)]
  rw [exactValue]
  exact le_local.trans (fold_min_le_start _ _)

theorem neighbor_at {ctx : Context} {n m s column : ℕ} {up : Bool}
    (input : Inputs ctx n) (live : s<n) (physical : s≤terminalHigh)
    (earlier : (next ctx).marks m s up ≤ view (input.regs column) s) :
    (next ctx).marks (m+1) s up ≤ unitValue (fun c i => digit (input.regs c) i) n s (neighborExpr ctx column up) := by
  have exactValue : unitValue (fun c i => digit (input.regs c) i) n s (neighborExpr ctx column up)=
      Rebate.neighborAt ctx.trim (hard ctx) s (view (input.regs column) s) up := by
    simp only [neighborExpr,Rebate.neighborAt,unitValue,Nat.add_zero,ite_eq_left live,
      view,input.hardPos s physical,input.hardNeg s physical]
  rw [exactValue]
  have neighbor : (next ctx).marks (m+1) s up ≤
      Rebate.neighborAt ctx.trim (hard ctx) s ((next ctx).marks m s up) up := min_le_right ..
  exact neighbor.trans (add_le_add_left earlier _)

def quadraticValue (ctx : Context) (m s : ℕ) : ℤ :=
  Rebate.quadratic ctx.trim ctx.old ctx.initial Grid.Q 2 ctx.level s m (Rebate.residual ctx.trim s m).toNat
    (ctx.group.score-2*ctx.trim) ctx.hitCap ctx.group

theorem quadratic_bound {ctx : Context} {m s : ℕ}
    (valid : ((ctx.group.score-2*ctx.trim:ℕ):ℤ) ≤ Rebate.residual ctx.trim s m ∧ 2 ≤ stageDegree ctx.group s) :
    (next ctx).marks m s true ≤ quadraticValue ctx m s := by
  have member : quadraticValue ctx m s ∈ offers ctx m s true := by
    apply List.mem_append_right
    simp [quadraticTwoOffers,valid,quadraticValue]
  exact le_local.trans (fold_min_le (List.mem_cons_of_mem _ member))

theorem evaluation_at {ctx : Context} {n s word : ℕ} {expr : LegendreP2.Joint.Packed.Expr}
    (input : Inputs ctx n) (live : s<n) (evaluated : evaluate n input.regs expr=some word) :
    view word s = unitValue (fun c i => digit (input.regs c) i) n s expr :=
  packed_value input.size input.coords_eq live evaluated

#print axioms truncation_at
#print axioms fallback_at
#print axioms neighbor_at
#print axioms quadratic_bound

end OppermannP2.HalfTerminalQuadratic.OrdinaryPackedRuns
