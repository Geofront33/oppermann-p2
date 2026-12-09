import Fixed800Lane3088End3272

open OppermannP2.FiniteFeeChord.Zero800 (reference lastLattice)
open OppermannP2.FiniteFeeChord.Zero800.Fixed (quoteAudit800)
open OppermannP2.CoupledLattice.Packed.Extended (State auditedRun auditedRun_join seedState)

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 20000000
set_option Elab.async false

namespace Fixed800Lane3088End3280

def state : State := ⟨⟨sharedWord% "Fixed800State3280-hard-up.bin", sharedWord% "Fixed800State3280-hard-neg.bin"⟩,
  ⟨sharedWord% "Fixed800State3280-mark-up.bin", sharedWord% "Fixed800State3280-mark-neg.bin"⟩,
  sharedWord% "Fixed800State3280-carry.bin"⟩

theorem batch :
    auditedRun quoteAudit800 reference lastLattice 0 3272 Fixed800Lane3088End3272.state 8 = some state :=
  packedCheck% "extended groups 3272–3280 and their shared quotes"

theorem checked :
    auditedRun quoteAudit800 reference lastLattice 0 3088 Fixed800Anchor3088.state 192 = some state :=
  @auditedRun_join quoteAudit800 reference lastLattice 0
    3088 184 8 Fixed800Anchor3088.state Fixed800Lane3088End3272.state state Fixed800Lane3088End3272.checked batch

end Fixed800Lane3088End3280
