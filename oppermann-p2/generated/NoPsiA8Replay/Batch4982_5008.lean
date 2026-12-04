import NoPsiA8Replay.Batch4976_4982
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block4864
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 4982 through 4992 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/4992.bin"
replayA8NoPsiSnapshot 4992 through 5008 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/5008.bin"
verifyA10NoPsiSlab row192 193,4983,5008,1771913074265 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block4864
