import NoPsiA8Replay.Batch3418_3436
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block3328
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 3436 through 3440 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/3440.bin"
replayA8NoPsiSnapshot 3440 through 3454 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/3454.bin"
verifyA10NoPsiSlab row121 122,3437,3454,1785530350723 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block3328
