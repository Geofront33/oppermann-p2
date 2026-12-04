import OppermannP2.HalfTableHighD3Stages.MiddleQuarter408
import OppermannP2.HalfTableQuarterStrideStages

/-! Extend the preceding aligned quarter-score checkpoint. -/

namespace OppermannP2.HalfTable.Packed.MiddleQuarter472
set_option maxHeartbeats 0
set_option maxRecDepth 60000
set_option Elab.async false
set_option trace.Oppermann.packedD3 true

namespace Seed
noncomputable abbrev output := MiddleQuarter408.output
end Seed

theorem seed_checked : runQuarter4 7229 88 384 HighQuarterSeed.output=some Seed.output :=
  MiddleQuarter408.joined

checkPackedQuarterStrideStage% 7229, 472, 64, 8, Seed.output

theorem joined : runQuarter4 7229 88 448 HighQuarterSeed.output=some output :=
  runQuarter4_join 7229 88 384 64 _ _ _ seed_checked checked

end OppermannP2.HalfTable.Packed.MiddleQuarter472
