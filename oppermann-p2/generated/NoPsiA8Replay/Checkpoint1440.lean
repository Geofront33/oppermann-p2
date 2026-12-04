import NoPsiA8Replay.Batch1408_1440
import NoPsiA8Replay.Join1280

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Observed1440
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
a8NoPsiEntry 1440 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/1440.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Observed1440

namespace OppermannP2.TailA8Repriced.NoFinitePsi
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
theorem checkpoint1440 : type_of% (Observed1440.at1440 (Block1280.at1440 joined1280)) := Observed1440.at1440 (Block1280.at1440 joined1280)
#print axioms checkpoint1440
end OppermannP2.TailA8Repriced.NoFinitePsi
