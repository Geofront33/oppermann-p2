import OppermannP2.HalfTerminalQuadraticRebate800WideHeadRuns

/-! Paired kernel timings on the same endpoint data and theorem statements. -/

namespace OppermannP2.HalfTerminalQuadratic.Rebate800WideRows

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000
set_option exponentiation.threshold 2000000
set_option profiler true

private theorem earlyBaseline : HeadQuoted 1600 1616 :=
  HeadQuoted.of_slice (columns := wideHeadRuns% 1600,16) (by decide +kernel) (by decide +kernel)

private theorem earlyFast : HeadQuoted 1600 1616 :=
  HeadQuoted.of_fast_slice (columns := wideHeadRuns% 1600,16) (by decide +kernel) (by decide +kernel)

private theorem denseFast : HeadQuoted 6496 6512 :=
  HeadQuoted.of_fast_slice (columns := wideHeadRuns% 6496,16) (by decide +kernel) (by decide +kernel)

private theorem denseBaseline : HeadQuoted 6496 6512 :=
  HeadQuoted.of_slice (columns := wideHeadRuns% 6496,16) (by decide +kernel) (by decide +kernel)

private theorem lateBaseline : HeadQuoted 7680 7696 :=
  HeadQuoted.of_slice (columns := wideHeadRuns% 7680,16) (by decide +kernel) (by decide +kernel)

private theorem lateFast : HeadQuoted 7680 7696 :=
  HeadQuoted.of_fast_slice (columns := wideHeadRuns% 7680,16) (by decide +kernel) (by decide +kernel)

#print axioms earlyFast
#print axioms denseFast
#print axioms lateFast

end OppermannP2.HalfTerminalQuadratic.Rebate800WideRows
