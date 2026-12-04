import NoPsiA8Replay.Batch2994_3010
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block2816
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 3010 through 3024 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/3024.bin"
replayA8NoPsiSnapshot 3024 through 3026 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/3026.bin"
verifyA10NoPsiSlab row96 97,3011,3026,1775566839744 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block2816
