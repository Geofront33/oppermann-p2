import NoPsiA8Replay.Batch4800_4804
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block4608
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 4804 through 4816 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/4816.bin"
replayA8NoPsiSnapshot 4816 through 4829 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/4829.bin"
verifyA10NoPsiSlab row185 186,4805,4829,1777282306108 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block4608
