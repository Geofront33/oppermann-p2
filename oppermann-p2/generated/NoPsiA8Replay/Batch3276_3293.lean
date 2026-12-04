import NoPsiA8Replay.Batch3259_3276
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block3072
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 3276 through 3280 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/3280.bin"
replayA8NoPsiSnapshot 3280 through 3293 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/3293.bin"
verifyA10NoPsiSlab row112 113,3277,3293,1800714076624 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block3072
