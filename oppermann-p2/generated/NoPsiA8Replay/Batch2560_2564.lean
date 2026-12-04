import NoPsiA8Replay.Entry2560
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block2560
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 2560 through 2564 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/2564.bin"
verifyA10NoPsiSlab row65 66,2551,2564,1749328312971 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block2560
