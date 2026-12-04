import NoPsiA8Replay.Batch6037_6064
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block5888
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 6064 through 6068 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/6068.bin"
verifyA10NoPsiSlab row229 230,6038,6068,1788054450775 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block5888
