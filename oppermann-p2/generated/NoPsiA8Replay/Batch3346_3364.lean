import NoPsiA8Replay.Batch3328_3346
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block3328
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 3346 through 3360 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/3360.bin"
replayA8NoPsiSnapshot 3360 through 3364 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/3364.bin"
verifyA10NoPsiSlab row116 117,3347,3364,1752710221213 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block3328
