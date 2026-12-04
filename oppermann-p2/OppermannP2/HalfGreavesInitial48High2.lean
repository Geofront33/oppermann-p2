import OppermannP2.HalfGreavesInitial48High1

namespace OppermannP2.HalfGreaves.Reduced.Initial48

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high2176 : highAcc rowCost 2176 128 (322344882465, 44740083904) = (330762766140, 52991022608) := by decide +kernel

theorem throughHigh2176 : highAcc rowCost 2176 1152 (0,0) = (330762766140, 52991022608) :=
  @joinHigh rowCost 2176 128 1024 (0,0) (322344882465, 44740083904) (330762766140, 52991022608) throughHigh2304 high2176

set_option maxHeartbeats 0 in
private theorem high2048 : highAcc rowCost 2048 128 (330762766140, 52991022608) = (338964060949, 61680136018) := by decide +kernel

theorem throughHigh2048 : highAcc rowCost 2048 1280 (0,0) = (338964060949, 61680136018) :=
  @joinHigh rowCost 2048 128 1152 (0,0) (330762766140, 52991022608) (338964060949, 61680136018) throughHigh2176 high2048

set_option maxHeartbeats 0 in
private theorem high1920 : highAcc rowCost 1920 128 (338964060949, 61680136018) = (349947751282, 70858541026) := by decide +kernel

theorem throughHigh1920 : highAcc rowCost 1920 1408 (0,0) = (349947751282, 70858541026) :=
  @joinHigh rowCost 1920 128 1280 (0,0) (338964060949, 61680136018) (349947751282, 70858541026) throughHigh2048 high1920

set_option maxHeartbeats 0 in
private theorem high1792 : highAcc rowCost 1792 128 (349947751282, 70858541026) = (359615676400, 80574373717) := by decide +kernel

theorem throughHigh1792 : highAcc rowCost 1792 1536 (0,0) = (359615676400, 80574373717) :=
  @joinHigh rowCost 1792 128 1408 (0,0) (349947751282, 70858541026) (359615676400, 80574373717) throughHigh1920 high1792

end OppermannP2.HalfGreaves.Reduced.Initial48
