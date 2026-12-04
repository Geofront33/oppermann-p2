import NoPsiA8Replay.Batch4536_4560
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block4352
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 4560 through 4576 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/4576.bin"
replayA8NoPsiSnapshot 4576 through 4584 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/4584.bin"
verifyA10NoPsiSlab row175 176,4561,4584,1763872066464 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block4352
