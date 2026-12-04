import NoPsiA8Replay.Entry5888
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block5888
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 5888 through 5904 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/5904.bin"
replayA8NoPsiSnapshot 5904 through 5913 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/5913.bin"
verifyA10NoPsiSlab row224 225,5883,5913,1754650885181 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block5888
