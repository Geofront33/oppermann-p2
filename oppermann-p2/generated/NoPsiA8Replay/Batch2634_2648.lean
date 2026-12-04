import NoPsiA8Replay.Batch2620_2634
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block2560
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 2634 through 2640 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/2640.bin"
replayA8NoPsiSnapshot 2640 through 2648 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/2648.bin"
verifyA10NoPsiSlab row71 72,2635,2648,1789886931432 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block2560
