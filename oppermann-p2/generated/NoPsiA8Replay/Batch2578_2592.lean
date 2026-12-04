import NoPsiA8Replay.Batch2564_2578
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block2560
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 2578 through 2592 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/2592.bin"
verifyA10NoPsiSlab row67 68,2579,2592,1762460323067 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block2560
