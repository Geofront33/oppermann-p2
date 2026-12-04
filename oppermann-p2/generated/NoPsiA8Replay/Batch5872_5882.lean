import NoPsiA8Replay.Batch5852_5872
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block5632
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 5872 through 5882 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/5882.bin"
verifyA10NoPsiSlab row223 224,5853,5882,1790369974438 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block5632
