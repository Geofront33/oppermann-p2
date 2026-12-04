import NoPsiA8Replay.Batch5086_5104
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block4864
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 5104 through 5113 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/5113.bin"
verifyA10NoPsiSlab row196 197,5087,5113,1748679688758 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block4864
