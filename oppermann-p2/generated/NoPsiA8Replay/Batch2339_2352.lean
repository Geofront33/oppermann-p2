import NoPsiA8Replay.Batch2326_2339
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block2304
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 2339 through 2352 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/2352.bin"
verifyA10NoPsiSlab row49 50,2340,2352,1742830371670 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block2304
