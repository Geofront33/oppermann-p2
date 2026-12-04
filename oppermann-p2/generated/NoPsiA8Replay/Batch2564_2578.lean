import NoPsiA8Replay.Batch2560_2564
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block2560
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 2564 through 2576 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/2576.bin"
replayA8NoPsiSnapshot 2576 through 2578 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/2578.bin"
verifyA10NoPsiSlab row66 67,2565,2578,1755927878829 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block2560
