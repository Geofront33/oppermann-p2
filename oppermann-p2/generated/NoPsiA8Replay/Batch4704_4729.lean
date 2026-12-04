import NoPsiA8Replay.Batch4680_4704
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block4608
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 4704 through 4720 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/4720.bin"
replayA8NoPsiSnapshot 4720 through 4729 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/4729.bin"
verifyA10NoPsiSlab row181 182,4705,4729,1750144175226 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block4608
