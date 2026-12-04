import NoPsiA8Replay.Batch5822_5840
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block5632
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 5840 through 5852 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/5852.bin"
verifyA10NoPsiSlab row222 223,5823,5852,1783990620733 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block5632
