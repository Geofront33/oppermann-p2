import NoPsiA8Replay.Batch3918_3936
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block3840
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 3936 through 3939 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/3939.bin"
verifyA10NoPsiSlab row146 147,3919,3939,1747597330279 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block3840
