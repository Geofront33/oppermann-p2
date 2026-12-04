import NoPsiA8Replay.Batch3717_3737
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block3584
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 3737 through 3744 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/3744.bin"
replayA8NoPsiSnapshot 3744 through 3757 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/3757.bin"
verifyA10NoPsiSlab row137 138,3738,3757,1751963812539 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block3584
