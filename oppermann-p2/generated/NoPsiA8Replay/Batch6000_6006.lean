import NoPsiA8Replay.Batch5975_6000
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block5888
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 6000 through 6006 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/6006.bin"
verifyA10NoPsiSlab row227 228,5976,6006,1774729332999 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block5888
