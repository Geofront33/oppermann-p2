import NoPsiA8Replay.Batch1909_1920
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block1792
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 1920 through 1931 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/1931.bin"
verifyA10NoPsiSlab row13 14,1921,1931,1731669436712 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block1792
