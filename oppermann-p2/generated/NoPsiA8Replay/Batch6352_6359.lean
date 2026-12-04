import NoPsiA8Replay.Batch6326_6352
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block6144
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 6352 through 6359 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/6359.bin"
verifyA10NoPsiSlab row238 239,6327,6359,1766033762043 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block6144
