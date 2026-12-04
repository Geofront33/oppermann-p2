import NoPsiA8Replay.Batch3490_3508
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block3328
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 3508 through 3520 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/3520.bin"
replayA8NoPsiSnapshot 3520 through 3527 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/3527.bin"
verifyA10NoPsiSlab row125 126,3509,3527,1739527971816 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block3328
