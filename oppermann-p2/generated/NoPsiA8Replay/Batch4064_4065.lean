import NoPsiA8Replay.Batch4044_4064
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block3840
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 4064 through 4065 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/4065.bin"
verifyA10NoPsiSlab row152 153,4045,4065,1787432357400 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block3840
