import NoPsiA8Replay.Batch1867_1877
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block1792
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 1877 through 1887 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/1887.bin"
verifyA10NoPsiSlab row9 10,1878,1887,1834441724186 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block1792
