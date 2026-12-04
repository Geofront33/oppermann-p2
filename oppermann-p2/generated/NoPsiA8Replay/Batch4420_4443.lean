import NoPsiA8Replay.Batch4416_4420
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block4352
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 4420 through 4432 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/4432.bin"
replayA8NoPsiSnapshot 4432 through 4443 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/4443.bin"
verifyA10NoPsiSlab row169 170,4421,4443,1779908528233 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block4352
