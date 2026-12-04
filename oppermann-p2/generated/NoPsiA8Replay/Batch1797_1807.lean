import NoPsiA8Replay.Batch1792_1797
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block1792
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 1797 through 1807 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/1807.bin"
verifyA10NoPsiSlab row1 2,1798,1807,1783513910433 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block1792
