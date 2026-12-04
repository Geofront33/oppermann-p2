import OppermannP2.HalfGreavesInitial48High4

namespace OppermannP2.HalfGreaves.Reduced.Initial48

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high640 : highAcc rowCost 640 128 (409824073212, 178342114669) = (413843443062, 193321858870) := by decide +kernel

theorem throughHigh640 : highAcc rowCost 640 2688 (0,0) = (413843443062, 193321858870) :=
  @joinHigh rowCost 640 128 2560 (0,0) (409824073212, 178342114669) (413843443062, 193321858870) throughHigh768 high640

set_option maxHeartbeats 0 in
private theorem high512 : highAcc rowCost 512 128 (413843443062, 193321858870) = (417536861902, 209012767859) := by decide +kernel

theorem throughHigh512 : highAcc rowCost 512 2816 (0,0) = (417536861902, 209012767859) :=
  @joinHigh rowCost 512 128 2688 (0,0) (413843443062, 193321858870) (417536861902, 209012767859) throughHigh640 high512

set_option maxHeartbeats 0 in
private theorem high384 : highAcc rowCost 384 128 (417536861902, 209012767859) = (422604431853, 225480906396) := by decide +kernel

theorem throughHigh384 : highAcc rowCost 384 2944 (0,0) = (422604431853, 225480906396) :=
  @joinHigh rowCost 384 128 2816 (0,0) (417536861902, 209012767859) (422604431853, 225480906396) throughHigh512 high384

set_option maxHeartbeats 0 in
private theorem high256 : highAcc rowCost 256 128 (422604431853, 225480906396) = (427767670739, 242858737665) := by decide +kernel

theorem throughHigh256 : highAcc rowCost 256 3072 (0,0) = (427767670739, 242858737665) :=
  @joinHigh rowCost 256 128 2944 (0,0) (422604431853, 225480906396) (427767670739, 242858737665) throughHigh384 high256

end OppermannP2.HalfGreaves.Reduced.Initial48
