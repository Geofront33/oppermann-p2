import NoPsiA8Replay.Batch3074_3090
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block3072
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 3090 through 3104 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/3104.bin"
replayA8NoPsiSnapshot 3104 through 3106 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/3106.bin"
verifyA10NoPsiSlab row101 102,3091,3106,1807891434479 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block3072
