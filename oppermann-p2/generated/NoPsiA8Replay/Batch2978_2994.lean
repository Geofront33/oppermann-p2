import NoPsiA8Replay.Batch2962_2978
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block2816
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 2978 through 2992 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/2992.bin"
replayA8NoPsiSnapshot 2992 through 2994 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/2994.bin"
verifyA10NoPsiSlab row94 95,2979,2994,1762367632225 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block2816
