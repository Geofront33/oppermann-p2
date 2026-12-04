import NoPsiA8Replay.Batch1920_1931
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block1792
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 1931 through 1936 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/1936.bin"
replayA8NoPsiSnapshot 1936 through 1942 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/1942.bin"
verifyA10NoPsiSlab row14 15,1932,1942,1736837227617 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block1792
