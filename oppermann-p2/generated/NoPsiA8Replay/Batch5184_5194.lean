import NoPsiA8Replay.Batch5167_5184
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block5120
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 5184 through 5194 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/5194.bin"
verifyA10NoPsiSlab row199 200,5168,5194,1769499293851 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block5120
