import NoPsiA8Replay.Batch2074_2085
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block2048
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 2085 through 2096 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/2096.bin"
verifyA10NoPsiSlab row28 29,2086,2096,1828159842422 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block2048
