import NoPsiA8Replay.Batch5498_5520
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block5376
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 5520 through 5527 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/5527.bin"
verifyA10NoPsiSlab row211 212,5499,5527,1755363185733 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block5376
