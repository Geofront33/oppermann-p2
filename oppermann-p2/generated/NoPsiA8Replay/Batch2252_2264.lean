import NoPsiA8Replay.Batch2240_2252
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block2048
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 2252 through 2256 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/2256.bin"
replayA8NoPsiSnapshot 2256 through 2264 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/2264.bin"
verifyA10NoPsiSlab row42 43,2253,2264,1804436979233 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block2048
