import NoPsiA8Replay.Batch2228_2240
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block2048
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 2240 through 2252 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/2252.bin"
verifyA10NoPsiSlab row41 42,2241,2252,1798570077084 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block2048
