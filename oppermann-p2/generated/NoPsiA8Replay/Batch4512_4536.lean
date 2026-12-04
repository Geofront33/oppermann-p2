import NoPsiA8Replay.Batch4489_4512
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block4352
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 4512 through 4528 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/4528.bin"
replayA8NoPsiSnapshot 4528 through 4536 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/4536.bin"
verifyA10NoPsiSlab row173 174,4513,4536,1750348753904 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block4352
