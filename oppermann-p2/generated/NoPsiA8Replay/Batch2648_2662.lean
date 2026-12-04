import NoPsiA8Replay.Batch2634_2648
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block2560
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 2648 through 2656 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/2656.bin"
replayA8NoPsiSnapshot 2656 through 2662 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/2662.bin"
verifyA10NoPsiSlab row72 73,2649,2662,1796139218798 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block2560
