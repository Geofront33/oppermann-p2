import NoPsiA8Replay.Batch4002_4023
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block3840
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 4023 through 4032 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/4032.bin"
replayA8NoPsiSnapshot 4032 through 4044 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/4044.bin"
verifyA10NoPsiSlab row151 152,4024,4044,1780005172643 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block3840
