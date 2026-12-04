import NoPsiA8Replay.Batch2008_2019
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block1792
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 2019 through 2030 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/2030.bin"
verifyA10NoPsiSlab row22 23,2020,2030,1792359996831 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block1792
