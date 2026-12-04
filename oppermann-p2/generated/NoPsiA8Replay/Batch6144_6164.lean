import NoPsiA8Replay.Entry6144
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block6144
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 6144 through 6160 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/6160.bin"
replayA8NoPsiSnapshot 6160 through 6164 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/6164.bin"
verifyA10NoPsiSlab row232 233,6133,6164,1766608349994 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block6144
