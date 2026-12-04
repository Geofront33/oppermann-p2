import NoPsiA8Replay.Batch3225_3242
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block3072
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 3242 through 3248 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/3248.bin"
replayA8NoPsiSnapshot 3248 through 3259 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/3259.bin"
verifyA10NoPsiSlab row110 111,3243,3259,1787566850371 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block3072
