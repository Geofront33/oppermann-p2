import NoPsiA8Replay.Batch2052_2063
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block2048
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 2063 through 2064 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/2064.bin"
replayA8NoPsiSnapshot 2064 through 2074 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/2074.bin"
verifyA10NoPsiSlab row26 27,2064,2074,1817333721007 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block2048
