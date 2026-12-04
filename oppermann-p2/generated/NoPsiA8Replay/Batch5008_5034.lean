import NoPsiA8Replay.Batch4982_5008
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block4864
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 5008 through 5024 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/5024.bin"
replayA8NoPsiSnapshot 5024 through 5034 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/5034.bin"
verifyA10NoPsiSlab row193 194,5009,5034,1778695684317 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block4864
