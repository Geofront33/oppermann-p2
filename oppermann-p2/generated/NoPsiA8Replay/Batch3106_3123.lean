import NoPsiA8Replay.Batch3090_3106
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block3072
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 3106 through 3120 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/3120.bin"
replayA8NoPsiSnapshot 3120 through 3123 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/3123.bin"
verifyA10NoPsiSlab row102 103,3107,3123,1734293455305 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block3072
