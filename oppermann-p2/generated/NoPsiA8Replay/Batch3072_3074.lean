import NoPsiA8Replay.Entry3072
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block3072
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 3072 through 3074 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/3074.bin"
verifyA10NoPsiSlab row99 100,3059,3074,1795249100153 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block3072
