import NoPsiA8Replay.Batch6293_6320
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block6144
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 6320 through 6326 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/6326.bin"
verifyA10NoPsiSlab row237 238,6294,6326,1759580665163 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block6144
