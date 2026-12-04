import NoPsiA8Replay.Batch3546_3565
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block3328
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 3565 through 3568 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/3568.bin"
replayA8NoPsiSnapshot 3568 through 3584 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/3584.bin"
verifyA10NoPsiSlab row128 129,3566,3584,1760300952637 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block3328
