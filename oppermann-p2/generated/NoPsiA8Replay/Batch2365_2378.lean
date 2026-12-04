import NoPsiA8Replay.Batch2352_2365
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block2304
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 2365 through 2368 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/2368.bin"
replayA8NoPsiSnapshot 2368 through 2378 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/2378.bin"
verifyA10NoPsiSlab row51 52,2366,2378,1755933281256 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block2304
