import NoPsiA8Replay.Batch2041_2048
import NoPsiA8Replay.Entry2048
import NoPsiA8Replay.Join1792

namespace OppermannP2.TailA8Repriced.NoFinitePsi
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
theorem joined2048 : type_of% (Block2048.at2048 (Block1792.at2048 joined1792)) := Block2048.at2048 (Block1792.at2048 joined1792)
end OppermannP2.TailA8Repriced.NoFinitePsi
