import NoPsiA8Replay.Batch6006_6032
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block5888
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 6032 through 6037 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/6037.bin"
verifyA10NoPsiSlab row228 229,6007,6037,1781043851280 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block5888
