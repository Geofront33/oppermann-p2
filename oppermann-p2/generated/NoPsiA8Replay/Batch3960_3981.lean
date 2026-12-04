import NoPsiA8Replay.Batch3939_3960
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block3840
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 3960 through 3968 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/3968.bin"
replayA8NoPsiSnapshot 3968 through 3981 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/3981.bin"
verifyA10NoPsiSlab row148 149,3961,3981,1760679420765 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block3840
