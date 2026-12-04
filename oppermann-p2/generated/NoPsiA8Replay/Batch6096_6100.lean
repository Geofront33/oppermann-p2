import NoPsiA8Replay.Batch6068_6096
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block5888
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 6096 through 6100 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/6100.bin"
verifyA10NoPsiSlab row230 231,6069,6100,1753024932675 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block5888
