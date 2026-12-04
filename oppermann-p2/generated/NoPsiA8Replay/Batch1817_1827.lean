import NoPsiA8Replay.Batch1807_1817
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block1792
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 1817 through 1824 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/1824.bin"
replayA8NoPsiSnapshot 1824 through 1827 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/1827.bin"
verifyA10NoPsiSlab row3 4,1818,1827,1797524927347 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block1792
