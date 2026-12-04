import NoPsiA8Replay.Batch2946_2962
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block2816
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 2962 through 2976 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/2976.bin"
replayA8NoPsiSnapshot 2976 through 2978 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/2978.bin"
verifyA10NoPsiSlab row93 94,2963,2978,1756011939240 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block2816
