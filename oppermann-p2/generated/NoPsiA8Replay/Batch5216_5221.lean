import NoPsiA8Replay.Batch5194_5216
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block5120
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 5216 through 5221 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/5221.bin"
verifyA10NoPsiSlab row200 201,5195,5221,1775392775943 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block5120
