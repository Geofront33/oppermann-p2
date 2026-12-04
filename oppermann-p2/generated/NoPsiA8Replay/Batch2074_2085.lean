import NoPsiA8Replay.Batch2063_2074
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block2048
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 2074 through 2080 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/2080.bin"
replayA8NoPsiSnapshot 2080 through 2085 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/2085.bin"
verifyA10NoPsiSlab row27 28,2075,2085,1823973509678 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block2048
