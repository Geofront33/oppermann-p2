import NoPsiA8Replay.Batch3174_3191
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block3072
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 3191 through 3200 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/3200.bin"
replayA8NoPsiSnapshot 3200 through 3208 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/3208.bin"
verifyA10NoPsiSlab row107 108,3192,3208,1768326227808 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block3072
