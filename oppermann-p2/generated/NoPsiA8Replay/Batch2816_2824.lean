import NoPsiA8Replay.Entry2816
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block2816
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 2816 through 2824 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/2824.bin"
verifyA10NoPsiSlab row83 84,2810,2824,1776891301339 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block2816
