import NoPsiA8Replay.Batch1817_1827
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block1792
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 1827 through 1837 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/1837.bin"
verifyA10NoPsiSlab row4 5,1828,1837,1802983927486 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block1792
