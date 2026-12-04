import NoPsiA8Replay.Entry3328
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block3328
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 3328 through 3344 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/3344.bin"
replayA8NoPsiSnapshot 3344 through 3346 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/3346.bin"
verifyA10NoPsiSlab row115 116,3329,3346,1745574153116 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block3328
