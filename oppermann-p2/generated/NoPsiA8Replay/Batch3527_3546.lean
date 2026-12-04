import NoPsiA8Replay.Batch3508_3527
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block3328
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 3527 through 3536 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/3536.bin"
replayA8NoPsiSnapshot 3536 through 3546 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/3546.bin"
verifyA10NoPsiSlab row126 127,3528,3546,1746078910443 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block3328
