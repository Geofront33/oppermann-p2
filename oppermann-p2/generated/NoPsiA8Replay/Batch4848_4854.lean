import NoPsiA8Replay.Batch4829_4848
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block4608
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 4848 through 4854 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/4854.bin"
verifyA10NoPsiSlab row186 187,4830,4854,1782987079481 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block4608
