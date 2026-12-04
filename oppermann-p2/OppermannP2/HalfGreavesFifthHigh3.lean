import OppermannP2.HalfGreavesFifthHigh2

namespace OppermannP2.HalfGreaves.Reduced.Fifth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high3072 : highAcc rowCost 3072 128 (292568685885, 51611629183) = (299472611115, 57977571624) := by decide +kernel

theorem throughHigh3072 : highAcc rowCost 3072 1664 (0,0) = (299472611115, 57977571624) :=
  @joinHigh rowCost 3072 128 1536 (0,0) (292568685885, 51611629183) (299472611115, 57977571624) throughHigh3200 high3072

set_option maxHeartbeats 0 in
private theorem high2944 : highAcc rowCost 2944 128 (299472611115, 57977571624) = (306137745880, 64635544484) := by decide +kernel

theorem throughHigh2944 : highAcc rowCost 2944 1792 (0,0) = (306137745880, 64635544484) :=
  @joinHigh rowCost 2944 128 1664 (0,0) (299472611115, 57977571624) (306137745880, 64635544484) throughHigh3072 high2944

set_option maxHeartbeats 0 in
private theorem high2816 : highAcc rowCost 2816 128 (306137745880, 64635544484) = (311769415390, 71578168257) := by decide +kernel

theorem throughHigh2816 : highAcc rowCost 2816 1920 (0,0) = (311769415390, 71578168257) :=
  @joinHigh rowCost 2816 128 1792 (0,0) (306137745880, 64635544484) (311769415390, 71578168257) throughHigh2944 high2816

set_option maxHeartbeats 0 in
private theorem high2688 : highAcc rowCost 2688 128 (311769415390, 71578168257) = (316998885147, 78808242304) := by decide +kernel

theorem throughHigh2688 : highAcc rowCost 2688 2048 (0,0) = (316998885147, 78808242304) :=
  @joinHigh rowCost 2688 128 1920 (0,0) (311769415390, 71578168257) (316998885147, 78808242304) throughHigh2816 high2688

end OppermannP2.HalfGreaves.Reduced.Fifth
