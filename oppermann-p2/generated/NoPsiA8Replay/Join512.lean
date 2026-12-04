import NoPsiA8Replay.Batch480_512
import NoPsiA8Replay.Entry512
import NoPsiA8Replay.Join256

namespace OppermannP2.TailA8Repriced.NoFinitePsi
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
theorem joined512 : type_of% (Block512.at512 (Block256.at512 joined256)) := Block512.at512 (Block256.at512 joined256)
end OppermannP2.TailA8Repriced.NoFinitePsi
