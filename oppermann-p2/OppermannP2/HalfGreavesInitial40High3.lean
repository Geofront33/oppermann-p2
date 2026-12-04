import OppermannP2.HalfGreavesInitial40High2

namespace OppermannP2.HalfGreaves.Reduced.Initial40

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high640 : highAcc rowCost 640 128 (431538811680, 120406652390) = (441722101395, 136286402530) := by decide +kernel

theorem throughHigh640 : highAcc rowCost 640 1664 (0,0) = (441722101395, 136286402530) :=
  @joinHigh rowCost 640 128 1536 (0,0) (431538811680, 120406652390) (441722101395, 136286402530) throughHigh768 high640

set_option maxHeartbeats 0 in
private theorem high512 : highAcc rowCost 512 128 (441722101395, 136286402530) = (451553175173, 153150881351) := by decide +kernel

theorem throughHigh512 : highAcc rowCost 512 1792 (0,0) = (451553175173, 153150881351) :=
  @joinHigh rowCost 512 128 1664 (0,0) (441722101395, 136286402530) (451553175173, 153150881351) throughHigh640 high512

set_option maxHeartbeats 0 in
private theorem high384 : highAcc rowCost 384 128 (451553175173, 153150881351) = (459859887701, 171024498964) := by decide +kernel

theorem throughHigh384 : highAcc rowCost 384 1920 (0,0) = (459859887701, 171024498964) :=
  @joinHigh rowCost 384 128 1792 (0,0) (451553175173, 153150881351) (459859887701, 171024498964) throughHigh512 high384

set_option maxHeartbeats 0 in
private theorem high256 : highAcc rowCost 256 128 (459859887701, 171024498964) = (467573355592, 189962757500) := by decide +kernel

theorem throughHigh256 : highAcc rowCost 256 2048 (0,0) = (467573355592, 189962757500) :=
  @joinHigh rowCost 256 128 1920 (0,0) (459859887701, 171024498964) (467573355592, 189962757500) throughHigh384 high256

end OppermannP2.HalfGreaves.Reduced.Initial40
