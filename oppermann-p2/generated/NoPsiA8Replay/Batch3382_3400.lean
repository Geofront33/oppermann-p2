import NoPsiA8Replay.Batch3364_3382
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block3328
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 3382 through 3392 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/3392.bin"
replayA8NoPsiSnapshot 3392 through 3400 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/3400.bin"
verifyA10NoPsiSlab row118 119,3383,3400,1765143725922 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block3328
