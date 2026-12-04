import NoPsiA8Replay.Batch1827_1837
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block1792
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 1837 through 1840 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/1840.bin"
replayA8NoPsiSnapshot 1840 through 1847 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/1847.bin"
verifyA10NoPsiSlab row5 6,1838,1847,1808463838442 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block1792
