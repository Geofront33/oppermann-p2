import NoPsiA8Replay.Batch5760_5762
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block5632
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 5762 through 5776 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/5776.bin"
replayA8NoPsiSnapshot 5776 through 5792 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/5792.bin"
verifyA10NoPsiSlab row220 221,5763,5792,1771096408189 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block5632
