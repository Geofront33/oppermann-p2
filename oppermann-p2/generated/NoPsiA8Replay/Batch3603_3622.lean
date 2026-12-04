import NoPsiA8Replay.Batch3584_3603
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block3584
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 3603 through 3616 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/3616.bin"
replayA8NoPsiSnapshot 3616 through 3622 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/3622.bin"
verifyA10NoPsiSlab row130 131,3604,3622,1774044234971 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block3584
