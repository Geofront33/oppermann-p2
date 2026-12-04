import NoPsiA8Replay.Batch4632_4656
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block4608
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 4656 through 4672 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/4672.bin"
replayA8NoPsiSnapshot 4672 through 4680 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/4680.bin"
verifyA10NoPsiSlab row179 180,4657,4680,1790190834870 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block4608
