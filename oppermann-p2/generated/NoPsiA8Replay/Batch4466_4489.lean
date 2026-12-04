import NoPsiA8Replay.Batch4464_4466
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block4352
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 4466 through 4480 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/4480.bin"
replayA8NoPsiSnapshot 4480 through 4489 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/4489.bin"
verifyA10NoPsiSlab row171 172,4467,4489,1792863307740 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block4352
