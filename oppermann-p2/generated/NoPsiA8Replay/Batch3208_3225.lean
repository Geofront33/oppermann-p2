import NoPsiA8Replay.Batch3191_3208
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block3072
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 3208 through 3216 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/3216.bin"
replayA8NoPsiSnapshot 3216 through 3225 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/3225.bin"
verifyA10NoPsiSlab row108 109,3209,3225,1775917055773 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block3072
