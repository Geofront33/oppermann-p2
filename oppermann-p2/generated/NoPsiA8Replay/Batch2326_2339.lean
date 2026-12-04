import NoPsiA8Replay.Batch2313_2326
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block2304
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 2326 through 2336 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/2336.bin"
replayA8NoPsiSnapshot 2336 through 2339 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/2339.bin"
verifyA10NoPsiSlab row48 49,2327,2339,1735109539557 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block2304
