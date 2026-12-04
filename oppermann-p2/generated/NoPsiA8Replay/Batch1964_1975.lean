import NoPsiA8Replay.Batch1953_1964
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block1792
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 1964 through 1968 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/1968.bin"
replayA8NoPsiSnapshot 1968 through 1975 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/1975.bin"
verifyA10NoPsiSlab row17 18,1965,1975,1759329163491 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block1792
