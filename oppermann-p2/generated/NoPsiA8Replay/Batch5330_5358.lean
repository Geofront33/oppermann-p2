import NoPsiA8Replay.Batch5328_5330
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block5120
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 5330 through 5344 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/5344.bin"
replayA8NoPsiSnapshot 5344 through 5358 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/5358.bin"
verifyA10NoPsiSlab row205 206,5331,5358,1761832883669 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block5120
