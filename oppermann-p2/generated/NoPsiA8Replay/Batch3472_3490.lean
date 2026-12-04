import NoPsiA8Replay.Batch3454_3472
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block3328
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 3472 through 3488 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/3488.bin"
replayA8NoPsiSnapshot 3488 through 3490 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/3490.bin"
verifyA10NoPsiSlab row123 124,3473,3490,1798764229656 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block3328
