import NoPsiA8Replay.Batch2404_2417
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block2304
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 2417 through 2430 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/2430.bin"
verifyA10NoPsiSlab row55 56,2418,2430,1783191501779 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block2304
