import NoPsiA8Replay.Batch2508_2522
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block2304
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 2522 through 2528 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/2528.bin"
replayA8NoPsiSnapshot 2528 through 2536 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/2536.bin"
verifyA10NoPsiSlab row63 64,2523,2536,1735745660395 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block2304
