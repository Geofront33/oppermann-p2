import NoPsiA8Replay.Entry1792
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block1792
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 1792 through 1797 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/1797.bin"
verifyA10NoPsiSlab row0 1,1788,1797,1777833018967 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block1792
