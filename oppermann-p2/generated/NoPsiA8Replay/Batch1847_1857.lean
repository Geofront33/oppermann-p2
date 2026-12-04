import NoPsiA8Replay.Batch1837_1847
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block1792
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 1847 through 1856 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/1856.bin"
replayA8NoPsiSnapshot 1856 through 1857 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/1857.bin"
verifyA10NoPsiSlab row6 7,1848,1857,1816258140370 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block1792
