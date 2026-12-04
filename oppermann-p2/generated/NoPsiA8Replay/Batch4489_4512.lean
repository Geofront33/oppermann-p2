import NoPsiA8Replay.Batch4466_4489
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block4352
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 4489 through 4496 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/4496.bin"
replayA8NoPsiSnapshot 4496 through 4512 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/4512.bin"
verifyA10NoPsiSlab row172 173,4490,4512,1799035563287 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block4352
