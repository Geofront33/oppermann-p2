import OppermannP2.HalfGreavesPilotHigh6

namespace OppermannP2.HalfGreaves.Pilot

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000

set_option maxHeartbeats 0 in
private theorem high512 : highAcc 512 128 (390062149312, 226910494400) = (392977594270, 241688332842) := by decide +kernel

theorem throughHigh512 : highAcc 512 3712 (0,0) = (392977594270, 241688332842) :=
  @joinHigh 512 128 3584 (0,0) (390062149312, 226910494400) (392977594270, 241688332842) throughHigh640 high512


set_option maxHeartbeats 0 in
private theorem high384 : highAcc 384 128 (392977594270, 241688332842) = (396994100333, 257175849173) := by decide +kernel

theorem throughHigh384 : highAcc 384 3840 (0,0) = (396994100333, 257175849173) :=
  @joinHigh 384 128 3712 (0,0) (392977594270, 241688332842) (396994100333, 257175849173) throughHigh512 high384


set_option maxHeartbeats 0 in
private theorem high256 : highAcc 256 128 (396994100333, 257175849173) = (400288866010, 273449624464) := by decide +kernel

theorem throughHigh256 : highAcc 256 3968 (0,0) = (400288866010, 273449624464) :=
  @joinHigh 256 128 3840 (0,0) (396994100333, 257175849173) (400288866010, 273449624464) throughHigh384 high256


set_option maxHeartbeats 0 in
private theorem high128 : highAcc 128 128 (400288866010, 273449624464) = (403590397183, 290551547223) := by decide +kernel

theorem throughHigh128 : highAcc 128 4096 (0,0) = (403590397183, 290551547223) :=
  @joinHigh 128 128 3968 (0,0) (400288866010, 273449624464) (403590397183, 290551547223) throughHigh256 high128


end OppermannP2.HalfGreaves.Pilot
