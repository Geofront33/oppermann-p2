import NoPsiA8Replay.Batch2339_2352
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block2304
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 2352 through 2365 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/2365.bin"
verifyA10NoPsiSlab row50 51,2353,2365,1750158027544 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block2304
