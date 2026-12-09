import Fixed800Lane3088End3280

open OppermannP2.FiniteFeeChord.Zero800 (reference lastLattice)
open OppermannP2.FiniteFeeChord.Zero800.Fixed (quoteAudit800)
open OppermannP2.CoupledLattice.Packed.Extended (State auditedRun auditedRun_join seedState)

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 20000000
set_option Elab.async false

namespace Fixed800Lane3088End3288

def state : State := ⟨⟨sharedWord% "Fixed800State3288-hard-up.bin", sharedWord% "Fixed800State3288-hard-neg.bin"⟩,
  ⟨sharedWord% "Fixed800State3288-mark-up.bin", sharedWord% "Fixed800State3288-mark-neg.bin"⟩,
  sharedWord% "Fixed800State3288-carry.bin"⟩

theorem batch :
    auditedRun quoteAudit800 reference lastLattice 0 3280 Fixed800Lane3088End3280.state 8 = some state :=
  packedCheck% "extended groups 3280–3288 and their shared quotes"

theorem checked :
    auditedRun quoteAudit800 reference lastLattice 0 3088 Fixed800Anchor3088.state 200 = some state :=
  @auditedRun_join quoteAudit800 reference lastLattice 0
    3088 192 8 Fixed800Anchor3088.state Fixed800Lane3088End3280.state state Fixed800Lane3088End3280.checked batch

end Fixed800Lane3088End3288
