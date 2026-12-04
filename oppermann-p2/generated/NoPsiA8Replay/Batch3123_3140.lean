import NoPsiA8Replay.Batch3106_3123
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block3072
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 3123 through 3136 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/3136.bin"
replayA8NoPsiSnapshot 3136 through 3140 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/3140.bin"
verifyA10NoPsiSlab row103 104,3124,3140,1742267603560 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block3072
