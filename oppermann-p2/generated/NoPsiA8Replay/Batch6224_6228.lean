import NoPsiA8Replay.Batch6196_6224
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block6144
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 6224 through 6228 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/6228.bin"
verifyA10NoPsiSlab row234 235,6197,6228,1779879064820 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block6144
