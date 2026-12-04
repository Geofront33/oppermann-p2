import NoPsiA8Replay.Batch1964_1975
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block1792
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 1975 through 1984 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/1984.bin"
replayA8NoPsiSnapshot 1984 through 1986 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/1986.bin"
verifyA10NoPsiSlab row18 19,1976,1986,1766255854038 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block1792
