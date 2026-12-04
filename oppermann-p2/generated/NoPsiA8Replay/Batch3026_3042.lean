import NoPsiA8Replay.Batch3010_3026
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block2816
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 3026 through 3040 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/3040.bin"
replayA8NoPsiSnapshot 3040 through 3042 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/3042.bin"
verifyA10NoPsiSlab row97 98,3027,3042,1782300197112 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block2816
