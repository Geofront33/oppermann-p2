import NoPsiA8Replay.Batch2144_2156
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block2048
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 2156 through 2160 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/2160.bin"
replayA8NoPsiSnapshot 2160 through 2168 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/2168.bin"
verifyA10NoPsiSlab row34 35,2157,2168,1751724352594 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block2048
