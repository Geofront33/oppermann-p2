import NoPsiA8Replay.Batch2019_2030
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block1792
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 2030 through 2032 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/2032.bin"
replayA8NoPsiSnapshot 2032 through 2041 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/2041.bin"
verifyA10NoPsiSlab row23 24,2031,2041,1799289997799 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block1792
