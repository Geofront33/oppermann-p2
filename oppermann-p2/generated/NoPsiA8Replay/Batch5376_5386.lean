import NoPsiA8Replay.Entry5376
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block5376
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 5376 through 5386 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/5386.bin"
verifyA10NoPsiSlab row206 207,5359,5386,1768214494053 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block5376
