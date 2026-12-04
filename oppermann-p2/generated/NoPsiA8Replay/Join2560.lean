import NoPsiA8Replay.Batch2550_2560
import NoPsiA8Replay.Entry2560
import NoPsiA8Replay.Join2304

namespace OppermannP2.TailA8Repriced.NoFinitePsi
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
theorem joined2560 : type_of% (Block2560.at2560 (Block2304.at2560 joined2304)) := Block2560.at2560 (Block2304.at2560 joined2304)
end OppermannP2.TailA8Repriced.NoFinitePsi
