import NoPsiA8Replay.Batch3208_3225
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block3072
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 3225 through 3232 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/3232.bin"
replayA8NoPsiSnapshot 3232 through 3242 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/3242.bin"
verifyA10NoPsiSlab row109 110,3226,3242,1781770796050 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block3072
