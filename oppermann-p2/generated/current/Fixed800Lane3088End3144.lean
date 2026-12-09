import Fixed800Lane3088End3136

open OppermannP2.FiniteFeeChord.Zero800 (reference lastLattice)
open OppermannP2.FiniteFeeChord.Zero800.Fixed (quoteAudit800)
open OppermannP2.CoupledLattice.Packed.Extended (State auditedRun auditedRun_join seedState)

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 20000000
set_option Elab.async false

namespace Fixed800Lane3088End3144

def state : State := ⟨⟨sharedWord% "Fixed800State3144-hard-up.bin", sharedWord% "Fixed800State3144-hard-neg.bin"⟩,
  ⟨sharedWord% "Fixed800State3144-mark-up.bin", sharedWord% "Fixed800State3144-mark-neg.bin"⟩,
  sharedWord% "Fixed800State3144-carry.bin"⟩

theorem batch :
    auditedRun quoteAudit800 reference lastLattice 0 3136 Fixed800Lane3088End3136.state 8 = some state :=
  packedCheck% "extended groups 3136–3144 and their shared quotes"

theorem checked :
    auditedRun quoteAudit800 reference lastLattice 0 3088 Fixed800Anchor3088.state 56 = some state :=
  @auditedRun_join quoteAudit800 reference lastLattice 0
    3088 48 8 Fixed800Anchor3088.state Fixed800Lane3088End3136.state state Fixed800Lane3088End3136.checked batch

end Fixed800Lane3088End3144
