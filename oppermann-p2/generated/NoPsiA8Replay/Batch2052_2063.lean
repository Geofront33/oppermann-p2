import NoPsiA8Replay.Batch2048_2052
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block2048
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 2052 through 2063 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/2063.bin"
verifyA10NoPsiSlab row25 26,2053,2063,1810567786361 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block2048
