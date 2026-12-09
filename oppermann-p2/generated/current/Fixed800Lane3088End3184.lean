import Fixed800Lane3088End3176

open OppermannP2.FiniteFeeChord.Zero800 (reference lastLattice)
open OppermannP2.FiniteFeeChord.Zero800.Fixed (quoteAudit800)
open OppermannP2.CoupledLattice.Packed.Extended (State auditedRun auditedRun_join seedState)

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 20000000
set_option Elab.async false

namespace Fixed800Lane3088End3184

def state : State := ⟨⟨sharedWord% "Fixed800State3184-hard-up.bin", sharedWord% "Fixed800State3184-hard-neg.bin"⟩,
  ⟨sharedWord% "Fixed800State3184-mark-up.bin", sharedWord% "Fixed800State3184-mark-neg.bin"⟩,
  sharedWord% "Fixed800State3184-carry.bin"⟩

theorem batch :
    auditedRun quoteAudit800 reference lastLattice 0 3176 Fixed800Lane3088End3176.state 8 = some state :=
  packedCheck% "extended groups 3176–3184 and their shared quotes"

theorem checked :
    auditedRun quoteAudit800 reference lastLattice 0 3088 Fixed800Anchor3088.state 96 = some state :=
  @auditedRun_join quoteAudit800 reference lastLattice 0
    3088 88 8 Fixed800Anchor3088.state Fixed800Lane3088End3176.state state Fixed800Lane3088End3176.checked batch

end Fixed800Lane3088End3184
