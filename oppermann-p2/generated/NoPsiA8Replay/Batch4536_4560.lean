import NoPsiA8Replay.Batch4512_4536
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block4352
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 4536 through 4544 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/4544.bin"
replayA8NoPsiSnapshot 4544 through 4560 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/4560.bin"
verifyA10NoPsiSlab row174 175,4537,4560,1757709070410 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block4352
