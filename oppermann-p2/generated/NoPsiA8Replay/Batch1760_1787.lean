import NoPsiA8Replay.Batch1728_1760
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block1536
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 1760 through 1776 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/1776.bin"
replayA8NoPsiSnapshot 1776 through 1787 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/1787.bin"
verifyA10NoPsiSlab row240 0,1782,1787,2328704687450 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block1536
