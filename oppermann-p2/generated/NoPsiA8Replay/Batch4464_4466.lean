import NoPsiA8Replay.Batch4443_4464
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block4352
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 4464 through 4466 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/4466.bin"
verifyA10NoPsiSlab row170 171,4444,4466,1786477291953 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block4352
