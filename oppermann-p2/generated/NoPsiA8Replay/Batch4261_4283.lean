import NoPsiA8Replay.Batch4256_4261
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block4096
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 4261 through 4272 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/4272.bin"
replayA8NoPsiSnapshot 4272 through 4283 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/4283.bin"
verifyA10NoPsiSlab row162 163,4262,4283,1791506642820 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block4096
