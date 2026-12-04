import NoPsiA8Replay.Batch2168_2180
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block2048
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 2180 through 2192 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/2192.bin"
verifyA10NoPsiSlab row36 37,2181,2192,1766314218905 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block2048
