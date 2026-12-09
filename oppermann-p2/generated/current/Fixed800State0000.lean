import Fixed800ReplayJoin
import SharedWordReader
import WordCertificate
import SplitHardPanel0000To0512

open OppermannP2.FiniteFeeChord.Zero800 (reference lastLattice)
open OppermannP2.FiniteFeeChord.Zero800.Fixed (quoteAudit800)
open OppermannP2.CoupledLattice.Packed.Extended (State auditedRun auditedRun_join seedState)

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 20000000
set_option Elab.async false

namespace Fixed800State0000

def state : State := ⟨⟨sharedWord% "Fixed800State0000-hard-up.bin", sharedWord% "Fixed800State0000-hard-neg.bin"⟩,
  ⟨sharedWord% "Fixed800State0000-mark-up.bin", sharedWord% "Fixed800State0000-mark-neg.bin"⟩,
  0⟩

theorem initialized :
    seedState reference lastLattice 0
        (OppermannP2.HalfTerminalQuadratic.Rebased.liftPacked 17664 SplitHardBlock0112To0128.endpoint) =
      some state :=
  packedCheck% "extended initial marks and lifted ordinary words"

theorem checked : auditedRun quoteAudit800 reference lastLattice 0 0 state 0 = some state :=
  packedCheck% "initial head score and high-address tail"

end Fixed800State0000
