import NoPsiA8Replay.Batch4304_4305
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block4096
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 4305 through 4320 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/4320.bin"
replayA8NoPsiSnapshot 4320 through 4328 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/4328.bin"
verifyA10NoPsiSlab row164 165,4306,4328,1746631222136 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block4096
