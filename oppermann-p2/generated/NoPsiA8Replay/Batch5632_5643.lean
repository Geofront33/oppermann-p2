import NoPsiA8Replay.Entry5632
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block5632
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 5632 through 5643 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/5643.bin"
verifyA10NoPsiSlab row215 216,5615,5643,1781719483203 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block5632
