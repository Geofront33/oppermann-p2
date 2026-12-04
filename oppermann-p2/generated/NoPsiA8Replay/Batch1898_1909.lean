import NoPsiA8Replay.Batch1887_1898
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block1792
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 1898 through 1904 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/1904.bin"
replayA8NoPsiSnapshot 1904 through 1909 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/1909.bin"
verifyA10NoPsiSlab row11 12,1899,1909,1716067606615 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block1792
