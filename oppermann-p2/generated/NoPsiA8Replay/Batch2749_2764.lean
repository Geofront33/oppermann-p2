import NoPsiA8Replay.Batch2734_2749
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block2560
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 2749 through 2752 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/2752.bin"
replayA8NoPsiSnapshot 2752 through 2764 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/2764.bin"
verifyA10NoPsiSlab row79 80,2750,2764,1750285827060 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block2560
