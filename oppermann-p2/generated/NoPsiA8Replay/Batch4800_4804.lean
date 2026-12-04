import NoPsiA8Replay.Batch4779_4800
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block4608
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 4800 through 4804 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/4804.bin"
verifyA10NoPsiSlab row184 185,4780,4804,1770386137741 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block4608
