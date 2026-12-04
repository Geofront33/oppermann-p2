import NoPsiA8Replay.Batch2884_2899
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block2816
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 2899 through 2912 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/2912.bin"
replayA8NoPsiSnapshot 2912 through 2914 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/2914.bin"
verifyA10NoPsiSlab row89 90,2900,2914,1814630534298 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block2816
