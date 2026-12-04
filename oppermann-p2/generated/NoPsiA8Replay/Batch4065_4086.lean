import NoPsiA8Replay.Batch4064_4065
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block3840
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 4065 through 4080 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/4080.bin"
replayA8NoPsiSnapshot 4080 through 4086 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/4086.bin"
verifyA10NoPsiSlab row153 154,4066,4086,1793588940060 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block3840
