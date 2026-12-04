import NoPsiA8Replay.Batch5302_5328
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block5120
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 5328 through 5330 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/5330.bin"
verifyA10NoPsiSlab row204 205,5303,5330,1754193544450 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block5120
