import NoPsiA8Replay.Batch4904_4928
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block4864
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 4928 through 4930 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/4930.bin"
verifyA10NoPsiSlab row189 190,4905,4930,1751900402290 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block4864
