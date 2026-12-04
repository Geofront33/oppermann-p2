import NoPsiA8Replay.Batch2869_2884
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block2816
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 2884 through 2896 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/2896.bin"
replayA8NoPsiSnapshot 2896 through 2899 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/2899.bin"
verifyA10NoPsiSlab row88 89,2885,2899,1807362145050 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block2816
