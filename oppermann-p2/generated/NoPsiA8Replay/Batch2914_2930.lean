import NoPsiA8Replay.Batch2899_2914
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block2816
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 2914 through 2928 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/2928.bin"
replayA8NoPsiSnapshot 2928 through 2930 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/2930.bin"
verifyA10NoPsiSlab row90 91,2915,2930,1736471203565 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block2816
