import NoPsiA8Replay.Batch4195_4217
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block4096
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 4217 through 4224 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/4224.bin"
replayA8NoPsiSnapshot 4224 through 4239 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/4239.bin"
verifyA10NoPsiSlab row160 161,4218,4239,1779094299729 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block4096
