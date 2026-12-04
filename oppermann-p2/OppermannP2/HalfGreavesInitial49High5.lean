import OppermannP2.HalfGreavesInitial49High4

namespace OppermannP2.HalfGreaves.Reduced.Initial49

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high768 : highAcc rowCost 768 128 (401460316616, 169869440458) = (405397658509, 184028404222) := by decide +kernel

theorem throughHigh768 : highAcc rowCost 768 2688 (0,0) = (405397658509, 184028404222) :=
  @joinHigh rowCost 768 128 2560 (0,0) (401460316616, 169869440458) (405397658509, 184028404222) throughHigh896 high768

set_option maxHeartbeats 0 in
private theorem high640 : highAcc rowCost 640 128 (405397658509, 184028404222) = (409015701455, 198839936475) := by decide +kernel

theorem throughHigh640 : highAcc rowCost 640 2816 (0,0) = (409015701455, 198839936475) :=
  @joinHigh rowCost 640 128 2688 (0,0) (405397658509, 184028404222) (409015701455, 198839936475) throughHigh768 high640

set_option maxHeartbeats 0 in
private theorem high512 : highAcc rowCost 512 128 (409015701455, 198839936475) = (413979851611, 214362973425) := by decide +kernel

theorem throughHigh512 : highAcc rowCost 512 2944 (0,0) = (413979851611, 214362973425) :=
  @joinHigh rowCost 512 128 2816 (0,0) (409015701455, 198839936475) (413979851611, 214362973425) throughHigh640 high512

set_option maxHeartbeats 0 in
private theorem high384 : highAcc rowCost 384 128 (413979851611, 214362973425) = (419014055233, 230717358852) := by decide +kernel

theorem throughHigh384 : highAcc rowCost 384 3072 (0,0) = (419014055233, 230717358852) :=
  @joinHigh rowCost 384 128 2944 (0,0) (413979851611, 214362973425) (419014055233, 230717358852) throughHigh512 high384

end OppermannP2.HalfGreaves.Reduced.Initial49
