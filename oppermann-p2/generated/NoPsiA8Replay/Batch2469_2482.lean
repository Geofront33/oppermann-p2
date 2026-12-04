import NoPsiA8Replay.Batch2456_2469
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block2304
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 2469 through 2480 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/2480.bin"
replayA8NoPsiSnapshot 2480 through 2482 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/2482.bin"
verifyA10NoPsiSlab row59 60,2470,2482,1809356820590 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block2304
