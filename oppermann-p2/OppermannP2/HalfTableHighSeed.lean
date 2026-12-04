import OppermannP2.HalfTablePackedTrace

/-! Checked wheel seed for the physical high D9 replay at master 14432. -/

namespace OppermannP2.HalfTable.Packed.HighSeed

set_option maxHeartbeats 0
set_option maxRecDepth 60000
set_option exponentiation.threshold 10000000

checkPackedSeed% 28913, 14432, 0

#print axioms seedChecked

end OppermannP2.HalfTable.Packed.HighSeed
