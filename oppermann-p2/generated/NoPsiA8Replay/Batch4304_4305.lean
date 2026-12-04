import NoPsiA8Replay.Batch4283_4304
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block4096
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 4304 through 4305 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/4305.bin"
verifyA10NoPsiSlab row163 164,4284,4305,1798111892635 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block4096
