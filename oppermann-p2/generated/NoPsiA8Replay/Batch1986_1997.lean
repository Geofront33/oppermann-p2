import NoPsiA8Replay.Batch1975_1986
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block1792
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 1986 through 1997 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/1997.bin"
verifyA10NoPsiSlab row19 20,1987,1997,1771211902858 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block1792
