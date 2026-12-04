import OppermannP2.HalfTerminalQuadraticPackedSuffix
import OppermannP2.HalfTerminalQuadraticPackedCache
import OppermannP2.HalfTerminalQuadraticPackedPrune

/-! Evaluate a terminal transition at only the retained addresses. -/

namespace OppermannP2.HalfTerminalQuadratic

open LegendreP2.FiniteSieve
open LegendreP2.FiniteSieve.Packed (Pair)
open LegendreP2.FiniteSieve.SimdWords (drop)
open LegendreP2.Joint.Packed (Expr)

def suffixPair (offset : ℕ) (word : Pair) : Pair :=
  ⟨drop word.a offset,drop word.b offset⟩

def PackedStage.suffix (offset : ℕ) (old : PackedStage) : PackedStage :=
  ⟨suffixPair offset old.hard,suffixPair offset old.mark0,suffixPair offset old.mark1,
    suffixPair offset old.mark2,suffixPair offset old.mark3⟩

def PackedStage.stepSuffixWith (transform : Expr → Expr) (offset half : ℕ) (coordinate : ℕ) (base : Pair)
    (old : PackedStage) (g : Group) (initial : Bool) (level previousWeight : ℕ) : Option PackedStage :=
  let count := half+1
  let masks := Simd.Cache.make count
  PackedStage.stepWith half masks coordinate base old g fun input m => do
    let code (upper : Bool) :=
      transform (suffixExpr offset (PackedProgram.markedColumn (offset+count) g initial upper level previousWeight m))
    let upper ← PackedCache.evaluateShared count masks input (code true)
    let lower ← PackedCache.evaluateShared count masks input (code false)
    return ⟨upper,lower⟩

def PackedStage.stepSuffix (offset half : ℕ) (coordinate : ℕ) (base : Pair)
    (old : PackedStage) (g : Group) (initial : Bool) (level previousWeight : ℕ) : Option PackedStage :=
  stepSuffixWith id offset half coordinate base old g initial level previousWeight

def PackedStage.stepSuffixPruned (offset half : ℕ) (coordinate : ℕ) (base : Pair)
    (old : PackedStage) (g : Group) (initial : Bool) (level previousWeight : ℕ) : Option PackedStage :=
  stepSuffixWith (prunePackedWindow (half+1)) offset half coordinate base old g initial level previousWeight

end OppermannP2.HalfTerminalQuadratic
