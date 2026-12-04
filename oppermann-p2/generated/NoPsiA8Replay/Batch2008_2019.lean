import NoPsiA8Replay.Batch1997_2008
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block1792
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 2008 through 2016 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/2016.bin"
replayA8NoPsiSnapshot 2016 through 2019 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/2019.bin"
verifyA10NoPsiSlab row21 22,2009,2019,1785305110162 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block1792
