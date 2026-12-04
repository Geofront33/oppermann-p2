import NoPsiA8Replay.Batch2300_2304
import NoPsiA8Replay.Entry2304
import NoPsiA8Replay.Join2048

namespace OppermannP2.TailA8Repriced.NoFinitePsi
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
theorem joined2304 : type_of% (Block2304.at2304 (Block2048.at2304 joined2048)) := Block2304.at2304 (Block2048.at2304 joined2048)
end OppermannP2.TailA8Repriced.NoFinitePsi
