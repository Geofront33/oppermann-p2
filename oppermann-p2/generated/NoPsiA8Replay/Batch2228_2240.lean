import NoPsiA8Replay.Batch2216_2228
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block2048
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 2228 through 2240 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/2240.bin"
verifyA10NoPsiSlab row40 41,2229,2240,1792653638975 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block2048
