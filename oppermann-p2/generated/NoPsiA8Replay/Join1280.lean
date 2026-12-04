import NoPsiA8Replay.Batch1248_1280
import NoPsiA8Replay.Entry1280
import NoPsiA8Replay.Join1024

namespace OppermannP2.TailA8Repriced.NoFinitePsi
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
theorem joined1280 : type_of% (Block1280.at1280 (Block1024.at1280 joined1024)) := Block1280.at1280 (Block1024.at1280 joined1024)
end OppermannP2.TailA8Repriced.NoFinitePsi
