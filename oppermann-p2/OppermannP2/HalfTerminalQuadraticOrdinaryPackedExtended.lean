import OppermannP2.HalfTerminalQuadraticOrdinaryPackedScan

/-! The fifth truncation layer at residual three has a distinct high-child register. -/

namespace OppermannP2.HalfTerminalQuadratic.OrdinaryPackedRuns

open Finset LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Direct25 (term)
open LegendreP2.Joint.Packed (Expr bias scalarTerm view)
open LegendreP2.Joint.Terminal.Machine (unitValue)
open LegendreP2.FiniteSieve.SimdWords (digit)
open RebatedPackedRuns (Context truncationCheck)
open PackedProgram (slot)
open private truncation_sound from OppermannP2.HalfTerminalQuadraticRebatedPackedRuns
open private unchargedTruncations fold_min_le from OppermannP2.HalfTerminalQuadraticSimpleRebate
open private offers le_local from OppermannP2.HalfTerminalQuadraticOrdinaryPackedRuns
open private addterm_mono from OppermannP2.HalfTerminalQuadraticPackedStage

set_option Elab.async false
set_option maxRecDepth 65000

def extraSlot (up : Bool) : ℕ := if up then 22 else 23

def extendedSlot (m : ℕ) (up : Bool) : ℕ := if m=8 then extraSlot up else slot m up

structure ExtendedInputs (ctx : Context) (n : ℕ) extends Inputs ctx n where
  extraChild : ∀ s ≤ terminalHigh, ∀ up, ctx.read 8 s up ≤ view (regs (extraSlot up)) s

def layerWith (register : ℕ → Bool → ℕ) (g : Group) (up : Bool) (m j : ℕ) : Expr :=
  let quote := Expr.get (register (m+j) (flip up j)) (j*g.score)
  if j=0 then quote else .term (g.low j) (g.high j) quote

def accumulatedWith (register : ℕ → Bool → ℕ) (g : Group) (up : Bool) (m : ℕ) : ℕ → Expr
  | 0 => layerWith register g up m 0
  | j+1 => .add (accumulatedWith register g up m j) (layerWith register g up m (j+1))

private theorem layerWith_at {register : ℕ → Bool → ℕ} {regs : ℕ → ℕ → ℕ} {n s m j : ℕ}
    {g : Group} {value : ℕ → ℤ} {up : Bool}
    (read : (regs (register (m+j) (flip up j)) (s+j*g.score) : ℤ)-bias=value j)
    (within : s+j*g.score<n) : unitValue regs n s (layerWith register g up m j)=term Grid.Q g value j := by
  by_cases zero : j=0
  · subst j
    have fit : s<n := by simpa using within
    simp only [Nat.add_zero,Nat.zero_mul] at read
    simp [layerWith,term,unitValue,fit,read]
  · simp only [layerWith,term,ite_eq_right zero,unitValue,ite_eq_left within,read,scalarTerm,addterm]

theorem accumulatedWith_at {register : ℕ → Bool → ℕ} {regs : ℕ → ℕ → ℕ} {n s m j : ℕ}
    {g : Group} {value : ℕ → ℤ} {up : Bool}
    (reads : ∀ k ≤ j, (regs (register (m+k) (flip up k)) (s+k*g.score) : ℤ)-bias=value k)
    (fits : s+j*g.score<n) :
    unitValue regs n s (accumulatedWith register g up m j)=∑ k ∈ range (j+1), term Grid.Q g value k := by
  induction j with
  | zero => simpa only [accumulatedWith,Nat.zero_add,Finset.sum_range_one] using
      (layerWith_at (up:=up) (reads 0 le_rfl) fits)
  | succ j ih =>
    have earlierFits := (Nat.add_le_add_left (Nat.mul_le_mul_right g.score (Nat.le_succ j)) s).trans_lt fits
    have earlier := ih (fun k hk => reads k (hk.trans (Nat.le_succ j))) earlierFits
    simp only [accumulatedWith,unitValue,Finset.sum_range_succ,earlier,
      layerWith_at (up:=up) (reads _ le_rfl) fits]

theorem extended_truncation_at {ctx : Context} {n m j s last : ℕ} {up : Bool}
    (input : ExtendedInputs ctx n) (channels : m+j<9) (space : s+j*ctx.group.score<n)
    (physical : s+j*ctx.group.score ≤ terminalHigh)
    (ordered : s≤last) (checked : truncationCheck ctx m j last up=true) :
    (next ctx).marks m s up ≤ unitValue (fun c i => digit (input.regs c) i) n s
      (accumulatedWith extendedSlot ctx.group up m j) := by
  obtain ⟨valid,correction⟩ := truncation_sound ordered checked
  let values (k : ℕ) := view (input.regs (extendedSlot (m+k) (flip up k))) (s+k*ctx.group.score)
  let children (k : ℕ) := ctx.read (m+k) (s+k*ctx.group.score) (flip up k)
  rw [accumulatedWith_at (value:=values) (fun _ _ => rfl) space]
  have terms : (∑ k ∈ range (j+1), term Grid.Q ctx.group children k) ≤
      ∑ k ∈ range (j+1), term Grid.Q ctx.group values k := by
    have child (k : ℕ) (hk : k ≤ j) : children k ≤ values k := by
      have live : s+k*ctx.group.score ≤ terminalHigh :=
        (Nat.add_le_add_left (Nat.mul_le_mul_right ctx.group.score hk) s).trans physical
      by_cases extra : m+k=8
      · simpa only [children,values,extendedSlot,extra,ite_true] using input.extraChild _ live (flip up k)
      · simpa only [children,values,extendedSlot,ite_eq_right extra] using
          input.child (m+k) (by omega) _ live (flip up k)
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

#print axioms accumulatedWith_at
#print axioms extended_truncation_at

end OppermannP2.HalfTerminalQuadratic.OrdinaryPackedRuns
