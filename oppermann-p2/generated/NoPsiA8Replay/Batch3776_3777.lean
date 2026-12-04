import NoPsiA8Replay.Batch3757_3776
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block3584
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 3776 through 3777 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/3777.bin"
verifyA10NoPsiSlab row138 139,3758,3777,1759093731414 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block3584
