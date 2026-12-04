import NoPsiA8Replay.Batch3436_3454
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block3328
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 3454 through 3456 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/3456.bin"
replayA8NoPsiSnapshot 3456 through 3472 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/3472.bin"
verifyA10NoPsiSlab row122 123,3455,3472,1792074136470 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block3328
