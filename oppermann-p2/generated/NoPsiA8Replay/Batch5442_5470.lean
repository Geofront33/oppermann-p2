import NoPsiA8Replay.Batch5440_5442
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block5376
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 5442 through 5456 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/5456.bin"
replayA8NoPsiSnapshot 5456 through 5470 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/5470.bin"
verifyA10NoPsiSlab row209 210,5443,5470,1787175575357 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block5376
