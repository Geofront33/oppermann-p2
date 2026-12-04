import NoPsiA8Replay.Batch5527_5552
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block5376
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 5552 through 5556 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/5556.bin"
verifyA10NoPsiSlab row212 213,5528,5556,1761570166744 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block5376
