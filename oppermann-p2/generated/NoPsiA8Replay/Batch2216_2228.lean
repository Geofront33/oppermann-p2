import NoPsiA8Replay.Batch2204_2216
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block2048
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 2216 through 2224 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/2224.bin"
replayA8NoPsiSnapshot 2224 through 2228 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/2228.bin"
verifyA10NoPsiSlab row39 40,2217,2228,1786757914205 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block2048
