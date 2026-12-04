import NoPsiA8Replay.Batch3072_3074
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block3072
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 3074 through 3088 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/3088.bin"
replayA8NoPsiSnapshot 3088 through 3090 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/3090.bin"
verifyA10NoPsiSlab row100 101,3075,3090,1801627362844 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block3072
