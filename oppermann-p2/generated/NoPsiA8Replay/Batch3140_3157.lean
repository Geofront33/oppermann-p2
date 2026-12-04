import NoPsiA8Replay.Batch3123_3140
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block3072
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 3140 through 3152 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/3152.bin"
replayA8NoPsiSnapshot 3152 through 3157 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/3157.bin"
verifyA10NoPsiSlab row104 105,3141,3157,1748593697308 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block3072
