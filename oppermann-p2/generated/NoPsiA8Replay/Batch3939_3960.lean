import NoPsiA8Replay.Batch3936_3939
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block3840
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 3939 through 3952 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/3952.bin"
replayA8NoPsiSnapshot 3952 through 3960 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/3960.bin"
verifyA10NoPsiSlab row147 148,3940,3960,1754240105775 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block3840
