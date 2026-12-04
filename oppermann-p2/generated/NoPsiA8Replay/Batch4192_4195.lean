import NoPsiA8Replay.Batch4173_4192
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block4096
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 4192 through 4195 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/4195.bin"
verifyA10NoPsiSlab row158 159,4174,4195,1766011540332 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block4096
