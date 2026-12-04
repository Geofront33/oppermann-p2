import OppermannP2.HalfTerminalFivePackedPrefix

/-! Compute a checkpoint interval using its supplied base words. -/

namespace OppermannP2.HalfTerminalFive

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.FiniteSieve.Packed (Pair)
open LegendreP2.Joint.Terminal.Machine (coords)
open HalfTerminalQuadratic (terminalHigh)
open Program (count)

noncomputable def stepPackedFrom (base : Pair) (stage : ℕ) (before : PackedState) :
    Option PackedState :=
  before.advance (Simd.Cache.make (terminalHigh+1)) (Simd.Cache.make count) coords base
    (decide (stageLevel stage=0)) ((stageLevel stage-832:ℕ):ℤ) (Layout.group stage)

def Observe := ℕ → PackedState → Bool

noncomputable def runPackedFrom (base : Pair) (observe : Observe) :
    ℕ → ℕ → PackedState → Option PackedState
  | _,0,s => some s
  | a,n+1,s => do
    if observe a s then
      let next ← stepPackedFrom base a s
      runPackedFrom base observe (a+1) n next
    else none

end OppermannP2.HalfTerminalFive
