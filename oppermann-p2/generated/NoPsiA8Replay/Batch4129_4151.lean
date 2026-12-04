import NoPsiA8Replay.Batch4128_4129
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block4096
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 4129 through 4144 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/4144.bin"
replayA8NoPsiSnapshot 4144 through 4151 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/4151.bin"
verifyA10NoPsiSlab row156 157,4130,4151,1752830018282 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block4096
