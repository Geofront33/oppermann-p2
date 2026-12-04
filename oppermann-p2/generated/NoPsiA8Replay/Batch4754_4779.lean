import NoPsiA8Replay.Batch4752_4754
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block4608
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 4754 through 4768 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/4768.bin"
replayA8NoPsiSnapshot 4768 through 4779 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/4779.bin"
verifyA10NoPsiSlab row183 184,4755,4779,1763938004962 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block4608
