import OppermannP2.HalfTerminalQuadraticOrdinaryPackedScan
import OppermannP2.HalfTerminalQuadraticPackedSecondOrder
import OppermannP2.HalfTerminalQuadraticOrdinaryQuadraticGeometry

/-! Evaluate the exact late quadratic offer for all selected addresses at once. -/

namespace OppermannP2.HalfTerminalQuadratic.OrdinaryPackedRuns

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.Joint.Packed (Expr view biasWord)
open LegendreP2.Joint.Terminal.Machine (unitValue)
open PackedUnitTruncation.Stage1601 (count)
open PackedSpans (Span Inside checkMagnitude magnitude_at)
open RebatedPackedRuns (Context)
open OrdinaryQuadraticGeometry (amount weight checkGeometry geometry_checked)
open private evaluateFull evaluateFull_eq from OppermannP2.HalfTerminalQuadraticOrdinaryPackedScan
open private packed_value from OppermannP2.HalfTerminalQuadraticRebatedPackedRuns

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 60000

noncomputable section

private theorem oldReads (previous : PackedState) :
    PackedAbove.Reads (fun c i => digit (childRegisters previous c) i) count previous.read := by
  refine ⟨fun _ _ => ⟨rfl,rfl⟩,?_⟩
  intro m small s live up
  interval_cases m <;> cases up <;> rfl

private def layerOne (ctx : Context) (m : ℕ) : Expr :=
  let term := PackedSecondOrder.termOne ctx.trim ctx.level ctx.group.score m ctx.group
  .add term term

private def layerTwo (ctx : Context) (m : ℕ) : Expr :=
  PackedSecondOrder.termTwo ctx.trim ctx.level ctx.group.score m ctx.group

private def withLayers (previous : PackedState) (one two : ℕ) (c : ℕ) : ℕ :=
  if c=24 then one else if c=25 then two else childRegisters previous c

def evalQuadraticSpans (j : ℕ) (previous : PackedState) (m : ℕ) (spans : List Span) : Option ℕ :=
  if spans.isEmpty then some (biasWord count) else
    let ctx := stepContext j previous
    if checkGeometry ctx m spans then do
      let one ← evaluateFull (childRegisters previous) (layerOne ctx m)
      let two ← evaluateFull (childRegisters previous) (layerTwo ctx m)
      if checkMagnitude count Simd.Cache.literal spans one && checkMagnitude count Simd.Cache.literal spans two then
        evaluateFull (withLayers previous one two) (PackedSecondOrder.finish m)
      else none
    else none

private theorem evaluation_read {regs : ℕ → ℕ} {w s : ℕ} {e : Expr}
    (coordinates : regs 20=LegendreP2.Joint.Terminal.Machine.coords) (live : s < count)
    (checked : evaluateFull regs e=some w) :
    view w s=unitValue (fun c i => digit (regs c) i) count s e := by
  rw [evaluateFull_eq] at checked
  exact packed_value (by decide) coordinates live checked


theorem evalQuadraticSpans_bound {j m s word : ℕ} {previous : PackedState} {spans : List Span}
    (checked : evalQuadraticSpans j previous m spans=some word)
    (small : m<4) (inside : Inside s spans) :
    (next (stepContext j previous)).marks m s true ≤ view word s := by
  let ctx := stepContext j previous
  have used : spans.isEmpty=false := by
    cases spans with
    | nil => simp [Inside] at inside
    | cons a rest => rfl
  simp only [evalQuadraticSpans,used,Bool.false_eq_true,ite_false] at checked
  split at checked
  next passed =>
    simp only [bind,Option.bind_eq_some_iff] at checked
    obtain ⟨one,readOne,two,readTwo,remainder⟩ := checked
    split at remainder
    next magnitudes =>
      obtain ⟨⟨seed,level,hits⟩,degree,room,oldFits,lower,upper,firstAbove,secondAbove⟩ :=
        geometry_checked (ctx:=ctx) passed inside
      have cap : terminalHigh < count := by decide
      have both : s+2*ctx.group.score < count := room.trans_lt cap
      have cell : s < count := (Nat.le_add_right _ _).trans_lt both
      obtain ⟨cOne,cTwo⟩ := Bool.and_eq_true_iff.mp (show
        checkMagnitude count Simd.Cache.literal spans one && checkMagnitude count Simd.Cache.literal spans two = true
        from magnitudes)
      have masks : Simd.Cache.literal = Simd.Cache.make count := Simd.Cache.literal_eq
      have fitOne := magnitude_at (word:=one) masks inside cell cOne
      have fitTwo := magnitude_at (word:=two) masks inside cell cTwo
      change evaluateFull (childRegisters previous) (layerOne ctx m)=some one at readOne
      change evaluateFull (childRegisters previous) (layerTwo ctx m)=some two at readTwo
      let old := fun c i => digit (childRegisters previous c) i
      let cached := fun c i => digit (withLayers previous one two c) i
      have oneRead : unitValue cached count s (.get 24 0) = 2*unitValue old count s
          (PackedSecondOrder.termOne ctx.trim ctx.level ctx.group.score m ctx.group) := by
        change unitValue (fun c i => digit (withLayers previous one two c) i) count s (.get 24 0) = _
        rw [unitValue, Nat.add_zero, ite_eq_left cell]
        change view one s = _
        rw [evaluation_read rfl cell readOne]
        simp only [layerOne,unitValue,old]
        omega
      have twoRead : unitValue cached count s (.get 25 0) = unitValue old count s
          (PackedSecondOrder.termTwo ctx.trim ctx.level ctx.group.score m ctx.group) := by
        change unitValue (fun c i => digit (withLayers previous one two c) i) count s (.get 25 0) = _
        rw [unitValue, Nat.add_zero, ite_eq_left cell]
        change view two s = _
        exact evaluation_read rfl cell readTwo
      have base : unitValue cached count s (.get (PackedProgram.slot m true) 0) =
          unitValue old count s (.get (PackedProgram.slot m true) 0) := by
        have slotSmall : PackedProgram.slot m true < 24 := by simp [PackedProgram.slot]; omega
        simp only [cached,old,unitValue,Nat.add_zero,ite_eq_left cell,withLayers,
          ite_eq_right (by omega : PackedProgram.slot m true ≠ 24),
          ite_eq_right (by omega : PackedProgram.slot m true ≠ 25)]
      have oneCached : unitValue cached count s (.get 24 0) = view one s := by
        simp only [cached,unitValue,Nat.add_zero,ite_eq_left cell,withLayers,ite_true,view]
      have twoCached : unitValue cached count s (.get 25 0) = view two s := by
        simp only [cached,unitValue,Nat.add_zero,ite_eq_left cell,withLayers,ite_false,ite_true,view,show (25:ℕ)≠24 by decide]
      rw [←oneCached] at fitOne
      rw [←twoCached] at fitTwo
      have finish := PackedSecondOrder.finish_eq_offer base oneRead twoRead fitOne.1 fitOne.2 fitTwo.1 fitTwo.2
      rw [oneRead] at fitOne
      rw [twoRead] at fitTwo
      have anchor : Rebate.residual ctx.trim s m=amount ctx m s := by
        exact (Int.toNat_of_nonneg (by unfold amount at lower; omega)).symm
      have quote := PackedSecondOrder.offer_at (oldReads previous) small both level oldFits anchor
        lower upper hits firstAbove secondAbove fitOne.1 fitOne.2 fitTwo.1 fitTwo.2
      rw [evaluation_read rfl cell remainder]
      change _ ≤ unitValue cached count s (PackedSecondOrder.finish m)
      rw [finish]
      have fit : ((weight ctx:ℕ):ℤ) ≤ Rebate.residual ctx.trim s m := by
        rw [anchor]
        exact_mod_cast show weight ctx ≤ amount ctx m s by omega
      have firstPrice := quadratic_bound (ctx:=ctx) (m:=m) (s:=s) ⟨fit,degree⟩
      rw [quote]
      simpa only [ctx,stepContext,quadraticValue,amount,weight] using firstPrice
    · cases remainder
  · cases checked

#print axioms evalQuadraticSpans_bound

end
end OppermannP2.HalfTerminalQuadratic.OrdinaryPackedRuns
