import NoPsiA8Replay.Entry2304
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block2304
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 2304 through 2313 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/2313.bin"
verifyA10NoPsiSlab row46 47,2301,2313,1721508166296 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block2304
