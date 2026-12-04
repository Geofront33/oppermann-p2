import NoPsiA8Replay.Entry4096
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block4096
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 4096 through 4107 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/4107.bin"
verifyA10NoPsiSlab row154 155,4087,4107,1799895389012 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block4096
