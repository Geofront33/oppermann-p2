import NoPsiA8Replay.Batch5913_5936
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block5888
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 5936 through 5944 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/5944.bin"
verifyA10NoPsiSlab row225 226,5914,5944,1761669421864 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block5888
