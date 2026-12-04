import NoPsiA8Replay.Batch2606_2620
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block2560
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 2620 through 2624 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/2624.bin"
replayA8NoPsiSnapshot 2624 through 2634 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/2634.bin"
verifyA10NoPsiSlab row70 71,2621,2634,1781626513695 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block2560
