import NoPsiA8Replay.Batch3877_3897
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block3840
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 3897 through 3904 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/3904.bin"
replayA8NoPsiSnapshot 3904 through 3918 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/3918.bin"
verifyA10NoPsiSlab row145 146,3898,3918,1740880808671 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block3840
