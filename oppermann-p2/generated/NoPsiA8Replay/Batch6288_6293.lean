import NoPsiA8Replay.Batch6260_6288
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block6144
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 6288 through 6293 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/6293.bin"
verifyA10NoPsiSlab row236 237,6261,6293,1753171134086 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block6144
