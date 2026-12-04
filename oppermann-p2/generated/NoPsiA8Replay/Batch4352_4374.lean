import NoPsiA8Replay.Entry4352
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block4352
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 4352 through 4368 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/4368.bin"
replayA8NoPsiSnapshot 4368 through 4374 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/4374.bin"
verifyA10NoPsiSlab row166 167,4352,4374,1760109706474 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block4352
