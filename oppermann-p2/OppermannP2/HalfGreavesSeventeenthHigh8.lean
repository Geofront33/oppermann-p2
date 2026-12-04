import OppermannP2.HalfGreavesSeventeenthHigh7

namespace OppermannP2.HalfGreaves.Reduced.Seventeenth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high2048 : highAcc rowCost 2048 128 (302713177029, 151189055965) = (304355450984, 159074298232) := by decide +kernel

theorem throughHigh2048 : highAcc rowCost 2048 4224 (0,0) = (304355450984, 159074298232) :=
  @joinHigh rowCost 2048 128 4096 (0,0) (302713177029, 151189055965) (304355450984, 159074298232) throughHigh2176 high2048

set_option maxHeartbeats 0 in
private theorem high1920 : highAcc rowCost 1920 128 (304355450984, 159074298232) = (306631947947, 167219831755) := by decide +kernel

theorem throughHigh1920 : highAcc rowCost 1920 4352 (0,0) = (306631947947, 167219831755) :=
  @joinHigh rowCost 1920 128 4224 (0,0) (304355450984, 159074298232) (306631947947, 167219831755) throughHigh2048 high1920

set_option maxHeartbeats 0 in
private theorem high1792 : highAcc rowCost 1792 128 (306631947947, 167219831755) = (308637176986, 175653472239) := by decide +kernel

theorem throughHigh1792 : highAcc rowCost 1792 4480 (0,0) = (308637176986, 175653472239) :=
  @joinHigh rowCost 1792 128 4352 (0,0) (306631947947, 167219831755) (308637176986, 175653472239) throughHigh1920 high1792

set_option maxHeartbeats 0 in
private theorem high1664 : highAcc rowCost 1664 128 (308637176986, 175653472239) = (310517784342, 184372678592) := by decide +kernel

theorem throughHigh1664 : highAcc rowCost 1664 4608 (0,0) = (310517784342, 184372678592) :=
  @joinHigh rowCost 1664 128 4480 (0,0) (308637176986, 175653472239) (310517784342, 184372678592) throughHigh1792 high1664

end OppermannP2.HalfGreaves.Reduced.Seventeenth
