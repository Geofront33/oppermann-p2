import NoPsiA8Replay.Batch3140_3157
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block3072
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 3157 through 3168 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/3168.bin"
replayA8NoPsiSnapshot 3168 through 3174 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/3174.bin"
verifyA10NoPsiSlab row105 106,3158,3174,1754645210260 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block3072
