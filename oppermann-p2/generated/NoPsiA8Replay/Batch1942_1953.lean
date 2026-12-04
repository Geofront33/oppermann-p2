import NoPsiA8Replay.Batch1931_1942
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block1792
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 1942 through 1952 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/1952.bin"
replayA8NoPsiSnapshot 1952 through 1953 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/1953.bin"
verifyA10NoPsiSlab row15 16,1943,1953,1744333127787 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block1792
