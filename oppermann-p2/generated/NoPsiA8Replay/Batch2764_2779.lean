import NoPsiA8Replay.Batch2749_2764
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block2560
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 2764 through 2768 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/2768.bin"
replayA8NoPsiSnapshot 2768 through 2779 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/2779.bin"
verifyA10NoPsiSlab row80 81,2765,2779,1756193175409 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block2560
