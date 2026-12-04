import NoPsiA8Replay.Batch4352_4374
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block4352
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 4374 through 4384 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/4384.bin"
replayA8NoPsiSnapshot 4384 through 4397 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/4397.bin"
verifyA10NoPsiSlab row167 168,4375,4397,1766791534344 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block4352
