import NoPsiA8Replay.Batch1986_1997
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block1792
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 1997 through 2000 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/2000.bin"
replayA8NoPsiSnapshot 2000 through 2008 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/2008.bin"
verifyA10NoPsiSlab row20 21,1998,2008,1778064493330 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block1792
