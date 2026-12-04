import NoPsiA8Replay.Batch2704_2719
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block2560
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 2719 through 2720 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/2720.bin"
replayA8NoPsiSnapshot 2720 through 2734 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/2734.bin"
verifyA10NoPsiSlab row77 78,2720,2734,1736562280107 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block2560
