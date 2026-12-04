import NoPsiA8Replay.Batch2930_2946
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block2816
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 2946 through 2960 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/2960.bin"
replayA8NoPsiSnapshot 2960 through 2962 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/2962.bin"
verifyA10NoPsiSlab row92 93,2947,2962,1748760258245 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block2816
