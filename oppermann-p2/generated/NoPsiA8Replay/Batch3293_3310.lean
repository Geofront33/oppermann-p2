import NoPsiA8Replay.Batch3276_3293
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block3072
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 3293 through 3296 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/3296.bin"
replayA8NoPsiSnapshot 3296 through 3310 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/3310.bin"
verifyA10NoPsiSlab row113 114,3294,3310,1807303876073 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block3072
