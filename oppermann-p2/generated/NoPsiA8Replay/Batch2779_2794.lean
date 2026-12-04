import NoPsiA8Replay.Batch2764_2779
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block2560
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 2779 through 2784 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/2784.bin"
replayA8NoPsiSnapshot 2784 through 2794 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/2794.bin"
verifyA10NoPsiSlab row81 82,2780,2794,1763682602116 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block2560
