import NoPsiA8Replay.Batch4729_4752
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block4608
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 4752 through 4754 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/4754.bin"
verifyA10NoPsiSlab row182 183,4730,4754,1757314193694 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block4608
