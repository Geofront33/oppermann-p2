import NoPsiA8Replay.Batch2978_2994
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block2816
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 2994 through 3008 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/3008.bin"
replayA8NoPsiSnapshot 3008 through 3010 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/3010.bin"
verifyA10NoPsiSlab row95 96,2995,3010,1769093983529 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block2816
