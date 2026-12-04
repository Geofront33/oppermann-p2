import OppermannP2.HalfTerminalQuadraticPackedUnitConstruct
import OppermannP2.HalfTerminalQuadraticPackedUnitSuffix
import OppermannP2.HalfTerminalQuadraticPackedSuffixStep

/-! Compute a succession of unit-axis stages on a fixed suffix of addresses. -/

namespace OppermannP2.HalfTerminalQuadratic.PackedUnitBatch

open LegendreP2.FiniteSieve
open LegendreP2.FiniteSieve.Packed (Pair)
open LegendreP2.Joint.Packed (Expr)
open PackedUnitPrograms (Context)
open PackedUnitStage (compile)
open PackedUnitThin (Run Recipe)
open PackedUnitTruncation.Stage1601 (count)
open private replace forcePair from OppermannP2.HalfTerminalQuadraticPackedUnitBatch

set_option Elab.async false
noncomputable section

private def lift (offset : ℕ) (state : PackedStage) : PackedStage :=
  let up (pair : Pair) := pair.map (fun word => word <<< (SimdWords.width*offset))
  ⟨up state.hard,up state.mark0,up state.mark1,up state.mark2,up state.mark3⟩

private def localContext (p : Program) (offset : ℕ) (old saved : PackedStage) : Context :=
  let source := p.context (lift offset old) (lift offset saved)
  let masks := Simd.Cache.make (count-offset)
  {source with corrections := fun j =>
    ((masks.mulDiv old.hard.a (p.group.high (j+1)) true).getD 0) <<< (SimdWords.width*offset)}

private def suffixRecipe (ctx : Context) (m : ℕ) (up : Bool) : Recipe → Expr
  | .truncation j => compile ctx m up (.truncation j 0)
  | .fallback => compile ctx m up (.fallback 0)
  | .neighbor => compile ctx m up (.neighbor 0)
  | .corner code price => compile ctx m up (.corner code price)

private def suffixProgram (ctx : Context) (offset m : ℕ) (up : Bool) : List Run → Expr
  | [] => .num 0
  | r::rs =>
    if r.stop ≤ offset then suffixProgram ctx offset m up rs
    else .left r.stop (suffixRecipe ctx m up r.recipe) (suffixProgram ctx offset m up rs)

private def makeSuffixChannel (p : Program) (offset : ℕ) (old saved : PackedStage) (m : ℕ) : Option PackedStage := do
  let ctx := localContext p offset old saved
  let upper ← ctx.evaluateSuffix offset (suffixProgram ctx offset m true (p.routes m true))
  let lower ← ctx.evaluateSuffix offset (suffixProgram ctx offset m false (p.routes m false))
  forcePair ⟨upper,lower⟩ fun pair => some (replace saved m pair)

def stepSuffix (offset : ℕ) (before : PackedStage) (p : Program) : Option PackedStage := do
  let span := terminalHigh-offset
  let hard ← Simd.stage (Simd.Cache.words (span+1) (Simd.Cache.make (span+1))) span p.group before.hard
  forcePair hard fun ready => do
    let zero : Pair := ⟨0,0⟩
    let a ← makeSuffixChannel p offset before ⟨ready,zero,zero,zero,zero⟩ 0
    let b ← makeSuffixChannel p offset before a 1
    let c ← makeSuffixChannel p offset before b 2
    makeSuffixChannel p offset before c 3

def runSuffix (offset : ℕ) : PackedStage → List Program → Option PackedStage
  | before,[] => some before
  | before,p::ps => do
    let next ← stepSuffix offset before p
    runSuffix offset next ps

end
end OppermannP2.HalfTerminalQuadratic.PackedUnitBatch
