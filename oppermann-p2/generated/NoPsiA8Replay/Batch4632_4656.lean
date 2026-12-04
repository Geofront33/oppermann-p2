import NoPsiA8Replay.Batch4608_4632
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block4608
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 4632 through 4640 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/4640.bin"
replayA8NoPsiSnapshot 4640 through 4656 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/4656.bin"
verifyA10NoPsiSlab row178 179,4633,4656,1784272045380 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block4608
