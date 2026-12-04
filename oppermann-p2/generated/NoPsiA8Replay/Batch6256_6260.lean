import NoPsiA8Replay.Batch6228_6256
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block6144
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 6256 through 6260 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/6260.bin"
verifyA10NoPsiSlab row235 236,6229,6260,1786359868322 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block6144
