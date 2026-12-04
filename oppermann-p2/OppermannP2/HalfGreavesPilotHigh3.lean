import OppermannP2.HalfGreavesPilotHigh2

namespace OppermannP2.HalfGreaves.Pilot

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000

set_option maxHeartbeats 0 in
private theorem high2560 : highAcc 2560 128 (313846408495, 60002018091) = (321252437378, 67473804805) := by decide +kernel

theorem throughHigh2560 : highAcc 2560 1664 (0,0) = (321252437378, 67473804805) :=
  @joinHigh 2560 128 1536 (0,0) (313846408495, 60002018091) (321252437378, 67473804805) throughHigh2688 high2560


set_option maxHeartbeats 0 in
private theorem high2432 : highAcc 2432 128 (321252437378, 67473804805) = (328402309217, 75304556577) := by decide +kernel

theorem throughHigh2432 : highAcc 2432 1792 (0,0) = (328402309217, 75304556577) :=
  @joinHigh 2432 128 1664 (0,0) (321252437378, 67473804805) (328402309217, 75304556577) throughHigh2560 high2432


set_option maxHeartbeats 0 in
private theorem high2304 : highAcc 2304 128 (328402309217, 75304556577) = (334443554691, 83487828385) := by decide +kernel

theorem throughHigh2304 : highAcc 2304 1920 (0,0) = (334443554691, 83487828385) :=
  @joinHigh 2304 128 1792 (0,0) (328402309217, 75304556577) (334443554691, 83487828385) throughHigh2432 high2304


set_option maxHeartbeats 0 in
private theorem high2176 : highAcc 2176 128 (334443554691, 83487828385) = (340053349522, 92029318484) := by decide +kernel

theorem throughHigh2176 : highAcc 2176 2048 (0,0) = (340053349522, 92029318484) :=
  @joinHigh 2176 128 1920 (0,0) (334443554691, 83487828385) (340053349522, 92029318484) throughHigh2304 high2176


end OppermannP2.HalfGreaves.Pilot
