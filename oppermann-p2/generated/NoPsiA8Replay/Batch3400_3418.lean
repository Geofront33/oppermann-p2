import NoPsiA8Replay.Batch3382_3400
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block3328
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 3400 through 3408 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/3408.bin"
replayA8NoPsiSnapshot 3408 through 3418 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/3418.bin"
verifyA10NoPsiSlab row119 120,3401,3418,1772022551449 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block3328
