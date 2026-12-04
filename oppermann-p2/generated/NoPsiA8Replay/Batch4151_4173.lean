import NoPsiA8Replay.Batch4129_4151
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block4096
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 4151 through 4160 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/4160.bin"
replayA8NoPsiSnapshot 4160 through 4173 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/4173.bin"
verifyA10NoPsiSlab row157 158,4152,4173,1759045050311 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block4096
