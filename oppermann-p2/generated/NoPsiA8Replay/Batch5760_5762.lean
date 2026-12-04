import NoPsiA8Replay.Batch5732_5760
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block5632
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 5760 through 5762 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/5762.bin"
verifyA10NoPsiSlab row219 220,5733,5762,1764480558688 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block5632
