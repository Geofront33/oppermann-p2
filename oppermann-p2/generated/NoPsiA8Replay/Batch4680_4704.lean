import NoPsiA8Replay.Batch4656_4680
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block4608
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 4680 through 4688 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/4688.bin"
replayA8NoPsiSnapshot 4688 through 4704 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/4704.bin"
verifyA10NoPsiSlab row180 181,4681,4704,1797179891958 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block4608
