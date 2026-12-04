import NoPsiA8Replay.Batch1797_1807
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block1792
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 1807 through 1808 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/1808.bin"
replayA8NoPsiSnapshot 1808 through 1817 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/1817.bin"
verifyA10NoPsiSlab row2 3,1808,1817,1789278403089 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block1792
