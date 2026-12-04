import NoPsiA8Replay.Batch1877_1887
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block1792
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 1887 through 1888 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/1888.bin"
replayA8NoPsiSnapshot 1888 through 1898 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/1898.bin"
verifyA10NoPsiSlab row10 11,1888,1898,1708289621254 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block1792
