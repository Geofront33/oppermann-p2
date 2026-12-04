import NoPsiA8Replay.Batch5386_5408
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block5376
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 5408 through 5414 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/5414.bin"
verifyA10NoPsiSlab row207 208,5387,5414,1774588464408 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block5376
