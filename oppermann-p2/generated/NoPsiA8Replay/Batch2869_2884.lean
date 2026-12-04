import NoPsiA8Replay.Batch2854_2869
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block2816
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 2869 through 2880 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/2880.bin"
replayA8NoPsiSnapshot 2880 through 2884 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/2884.bin"
verifyA10NoPsiSlab row87 88,2870,2884,1802274135295 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block2816
