import OppermannP2.HalfTableHighD3Stages.MiddleQuarter344
import OppermannP2.HalfTableQuarterStrideStages

/-! Extend the preceding aligned quarter-score checkpoint. -/

namespace OppermannP2.HalfTable.Packed.MiddleQuarter408
set_option maxHeartbeats 0
set_option maxRecDepth 60000
set_option Elab.async false
set_option trace.Oppermann.packedD3 true

namespace Seed
noncomputable abbrev output := MiddleQuarter344.output
end Seed

theorem seed_checked : runQuarter4 7229 88 320 HighQuarterSeed.output=some Seed.output :=
  MiddleQuarter344.joined

checkPackedQuarterStrideStage% 7229, 408, 64, 8, Seed.output

theorem joined : runQuarter4 7229 88 384 HighQuarterSeed.output=some output :=
  runQuarter4_join 7229 88 320 64 _ _ _ seed_checked checked

end OppermannP2.HalfTable.Packed.MiddleQuarter408
