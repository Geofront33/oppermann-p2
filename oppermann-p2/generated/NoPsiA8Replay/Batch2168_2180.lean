import NoPsiA8Replay.Batch2156_2168
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block2048
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 2168 through 2176 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/2176.bin"
replayA8NoPsiSnapshot 2176 through 2180 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/2180.bin"
verifyA10NoPsiSlab row35 36,2169,2180,1760007614784 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block2048
