import NoPsiA8Replay.Batch4239_4256
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block4096
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 4256 through 4261 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/4261.bin"
verifyA10NoPsiSlab row161 162,4240,4261,1785996896305 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block4096
