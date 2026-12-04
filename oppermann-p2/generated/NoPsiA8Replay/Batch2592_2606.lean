import NoPsiA8Replay.Batch2578_2592
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block2560
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 2592 through 2606 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/2606.bin"
verifyA10NoPsiSlab row68 69,2593,2606,1769022990025 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block2560
