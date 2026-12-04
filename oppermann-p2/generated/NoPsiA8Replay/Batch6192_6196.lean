import NoPsiA8Replay.Batch6164_6192
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block6144
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 6192 through 6196 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/6196.bin"
verifyA10NoPsiSlab row233 234,6165,6196,1773241319501 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block6144
