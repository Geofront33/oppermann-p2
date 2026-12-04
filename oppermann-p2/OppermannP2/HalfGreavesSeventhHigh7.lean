import OppermannP2.HalfGreavesSeventhHigh6

namespace OppermannP2.HalfGreaves.Reduced.Seventh

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high1280 : highAcc rowCost 1280 128 (343185041413, 175073593122) = (345247065245, 185666919092) := by decide +kernel

theorem throughHigh1280 : highAcc rowCost 1280 3712 (0,0) = (345247065245, 185666919092) :=
  @joinHigh rowCost 1280 128 3584 (0,0) (343185041413, 175073593122) (345247065245, 185666919092) throughHigh1408 high1280

set_option maxHeartbeats 0 in
private theorem high1152 : highAcc rowCost 1152 128 (345247065245, 185666919092) = (347218674140, 196660637202) := by decide +kernel

theorem throughHigh1152 : highAcc rowCost 1152 3840 (0,0) = (347218674140, 196660637202) :=
  @joinHigh rowCost 1152 128 3712 (0,0) (345247065245, 185666919092) (347218674140, 196660637202) throughHigh1280 high1152

set_option maxHeartbeats 0 in
private theorem high1024 : highAcc rowCost 1024 128 (347218674140, 196660637202) = (349275369112, 208078996137) := by decide +kernel

theorem throughHigh1024 : highAcc rowCost 1024 3968 (0,0) = (349275369112, 208078996137) :=
  @joinHigh rowCost 1024 128 3840 (0,0) (347218674140, 196660637202) (349275369112, 208078996137) throughHigh1152 high1024

set_option maxHeartbeats 0 in
private theorem high896 : highAcc rowCost 896 128 (349275369112, 208078996137) = (352338288017, 219970047346) := by decide +kernel

theorem throughHigh896 : highAcc rowCost 896 4096 (0,0) = (352338288017, 219970047346) :=
  @joinHigh rowCost 896 128 3968 (0,0) (349275369112, 208078996137) (352338288017, 219970047346) throughHigh1024 high896

end OppermannP2.HalfGreaves.Reduced.Seventh
