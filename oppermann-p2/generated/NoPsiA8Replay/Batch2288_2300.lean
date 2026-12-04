import NoPsiA8Replay.Batch2276_2288
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block2048
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 2288 through 2300 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/2300.bin"
verifyA10NoPsiSlab row45 46,2289,2300,1823812166903 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block2048
