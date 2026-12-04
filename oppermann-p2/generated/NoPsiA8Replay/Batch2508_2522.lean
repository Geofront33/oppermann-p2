import NoPsiA8Replay.Batch2495_2508
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block2304
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 2508 through 2512 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/2512.bin"
replayA8NoPsiSnapshot 2512 through 2522 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/2522.bin"
verifyA10NoPsiSlab row62 63,2509,2522,1729157555384 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block2304
