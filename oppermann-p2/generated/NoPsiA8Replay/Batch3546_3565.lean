import NoPsiA8Replay.Batch3527_3546
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block3328
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 3546 through 3552 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/3552.bin"
replayA8NoPsiSnapshot 3552 through 3565 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/3565.bin"
verifyA10NoPsiSlab row127 128,3547,3565,1753856197544 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block3328
