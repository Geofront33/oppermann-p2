import NoPsiA8Replay.Batch6352_6359
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block6144
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 6359 through 6368 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/6368.bin"
replayA8NoPsiSnapshot 6368 through 6369 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/6369.bin"
verifyA10NoPsiSlab row239 240,6360,6369,2667164808880 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block6144
