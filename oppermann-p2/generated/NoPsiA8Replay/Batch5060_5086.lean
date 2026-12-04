import NoPsiA8Replay.Batch5056_5060
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block4864
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 5060 through 5072 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/5072.bin"
replayA8NoPsiSnapshot 5072 through 5086 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/5086.bin"
verifyA10NoPsiSlab row195 196,5061,5086,1791387312461 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block4864
