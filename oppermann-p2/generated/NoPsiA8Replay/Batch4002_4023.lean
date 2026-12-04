import NoPsiA8Replay.Batch4000_4002
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block3840
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 4002 through 4016 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/4016.bin"
replayA8NoPsiSnapshot 4016 through 4023 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/4023.bin"
verifyA10NoPsiSlab row150 151,4003,4023,1773720468386 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block3840
