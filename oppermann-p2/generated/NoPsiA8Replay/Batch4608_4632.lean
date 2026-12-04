import NoPsiA8Replay.Entry4608
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block4608
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 4608 through 4624 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/4624.bin"
replayA8NoPsiSnapshot 4624 through 4632 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/4632.bin"
verifyA10NoPsiSlab row177 178,4609,4632,1777193947371 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block4608
