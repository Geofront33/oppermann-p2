import OppermannP2.HalfGreavesSeventhHigh4

namespace OppermannP2.HalfGreaves.Reduced.Seventh

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high2304 : highAcc rowCost 2304 128 (322484516626, 102584410078) = (325647299458, 110587242625) := by decide +kernel

theorem throughHigh2304 : highAcc rowCost 2304 2688 (0,0) = (325647299458, 110587242625) :=
  @joinHigh rowCost 2304 128 2560 (0,0) (322484516626, 102584410078) (325647299458, 110587242625) throughHigh2432 high2304

set_option maxHeartbeats 0 in
private theorem high2176 : highAcc rowCost 2176 128 (325647299458, 110587242625) = (328553596251, 118869617071) := by decide +kernel

theorem throughHigh2176 : highAcc rowCost 2176 2816 (0,0) = (328553596251, 118869617071) :=
  @joinHigh rowCost 2176 128 2688 (0,0) (325647299458, 110587242625) (328553596251, 118869617071) throughHigh2304 high2176

set_option maxHeartbeats 0 in
private theorem high2048 : highAcc rowCost 2048 128 (328553596251, 118869617071) = (331312441580, 127440701726) := by decide +kernel

theorem throughHigh2048 : highAcc rowCost 2048 2944 (0,0) = (331312441580, 127440701726) :=
  @joinHigh rowCost 2048 128 2816 (0,0) (328553596251, 118869617071) (331312441580, 127440701726) throughHigh2176 high2048

set_option maxHeartbeats 0 in
private theorem high1920 : highAcc rowCost 1920 128 (331312441580, 127440701726) = (333909183657, 136311474032) := by decide +kernel

theorem throughHigh1920 : highAcc rowCost 1920 3072 (0,0) = (333909183657, 136311474032) :=
  @joinHigh rowCost 1920 128 2944 (0,0) (331312441580, 127440701726) (333909183657, 136311474032) throughHigh2048 high1920

end OppermannP2.HalfGreaves.Reduced.Seventh
