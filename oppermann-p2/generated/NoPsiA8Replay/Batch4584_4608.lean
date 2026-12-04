import NoPsiA8Replay.Batch4560_4584
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block4352
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 4584 through 4592 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/4592.bin"
replayA8NoPsiSnapshot 4592 through 4608 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/4608.bin"
verifyA10NoPsiSlab row176 177,4585,4608,1771120701059 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block4352
