import NoPsiA8Replay.Batch1857_1867
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block1792
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 1867 through 1872 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/1872.bin"
replayA8NoPsiSnapshot 1872 through 1877 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/1877.bin"
verifyA10NoPsiSlab row8 9,1868,1877,1829493873666 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block1792
