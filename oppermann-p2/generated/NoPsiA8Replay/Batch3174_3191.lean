import NoPsiA8Replay.Batch3157_3174
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block3072
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 3174 through 3184 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/3184.bin"
replayA8NoPsiSnapshot 3184 through 3191 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/3191.bin"
verifyA10NoPsiSlab row106 107,3175,3191,1762332423110 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block3072
