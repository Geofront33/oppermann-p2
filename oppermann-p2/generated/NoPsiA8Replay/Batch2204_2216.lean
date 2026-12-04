import NoPsiA8Replay.Batch2192_2204
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block2048
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 2204 through 2208 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/2208.bin"
replayA8NoPsiSnapshot 2208 through 2216 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/2216.bin"
verifyA10NoPsiSlab row38 39,2205,2216,1778477292097 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block2048
