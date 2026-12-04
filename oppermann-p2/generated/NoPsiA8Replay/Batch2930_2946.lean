import NoPsiA8Replay.Batch2914_2930
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block2816
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 2930 through 2944 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/2944.bin"
replayA8NoPsiSnapshot 2944 through 2946 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/2946.bin"
verifyA10NoPsiSlab row91 92,2931,2946,1741784135664 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block2816
