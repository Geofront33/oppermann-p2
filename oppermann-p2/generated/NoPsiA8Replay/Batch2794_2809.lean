import NoPsiA8Replay.Batch2779_2794
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block2560
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 2794 through 2800 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/2800.bin"
replayA8NoPsiSnapshot 2800 through 2809 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/2809.bin"
verifyA10NoPsiSlab row82 83,2795,2809,1769415489972 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block2560
