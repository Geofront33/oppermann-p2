import NoPsiA8Replay.Batch3840_3857
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block3840
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 3857 through 3872 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/3872.bin"
replayA8NoPsiSnapshot 3872 through 3877 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/3877.bin"
verifyA10NoPsiSlab row143 144,3858,3877,1791154343824 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block3840
