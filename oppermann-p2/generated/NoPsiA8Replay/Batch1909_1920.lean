import NoPsiA8Replay.Batch1898_1909
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block1792
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 1909 through 1920 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/1920.bin"
verifyA10NoPsiSlab row12 13,1910,1920,1723822858064 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block1792
