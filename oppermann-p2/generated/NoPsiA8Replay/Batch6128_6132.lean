import NoPsiA8Replay.Batch6100_6128
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block5888
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 6128 through 6132 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/6132.bin"
verifyA10NoPsiSlab row231 232,6101,6132,1759877982641 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block5888
