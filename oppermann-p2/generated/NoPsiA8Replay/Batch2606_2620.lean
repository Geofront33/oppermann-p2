import NoPsiA8Replay.Batch2592_2606
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block2560
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 2606 through 2608 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/2608.bin"
replayA8NoPsiSnapshot 2608 through 2620 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/2620.bin"
verifyA10NoPsiSlab row69 70,2607,2620,1775600963900 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block2560
