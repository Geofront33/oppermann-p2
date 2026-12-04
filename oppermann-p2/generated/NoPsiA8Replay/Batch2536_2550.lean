import NoPsiA8Replay.Batch2522_2536
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block2304
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 2536 through 2544 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/2544.bin"
replayA8NoPsiSnapshot 2544 through 2550 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/2550.bin"
verifyA10NoPsiSlab row64 65,2537,2550,1742630410239 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block2304
