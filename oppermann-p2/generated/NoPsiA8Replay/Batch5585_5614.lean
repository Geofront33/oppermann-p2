import NoPsiA8Replay.Batch5584_5585
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block5376
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 5585 through 5600 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/5600.bin"
replayA8NoPsiSnapshot 5600 through 5614 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/5614.bin"
verifyA10NoPsiSlab row214 215,5586,5614,1775425280302 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block5376
