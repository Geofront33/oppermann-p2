import NoPsiA8Replay.Batch4956_4976
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block4864
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 4976 through 4982 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/4982.bin"
verifyA10NoPsiSlab row191 192,4957,4982,1765566421298 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block4864
