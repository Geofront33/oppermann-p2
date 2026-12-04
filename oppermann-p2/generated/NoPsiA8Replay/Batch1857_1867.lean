import NoPsiA8Replay.Batch1847_1857
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block1792
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 1857 through 1867 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/1867.bin"
verifyA10NoPsiSlab row7 8,1858,1867,1821750662411 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block1792
