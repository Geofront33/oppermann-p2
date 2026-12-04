import NoPsiA8Replay.Batch5414_5440
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block5376
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 5440 through 5442 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/5442.bin"
verifyA10NoPsiSlab row208 209,5415,5442,1780903098476 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block5376
