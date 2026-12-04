import NoPsiA8Replay.Entry3584
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block3584
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 3584 through 3600 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/3600.bin"
replayA8NoPsiSnapshot 3600 through 3603 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/3603.bin"
verifyA10NoPsiSlab row129 130,3585,3603,1766516522389 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block3584
