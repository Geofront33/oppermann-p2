import Fixed800Lane3088End3264

open OppermannP2.FiniteFeeChord.Zero800 (reference lastLattice)
open OppermannP2.FiniteFeeChord.Zero800.Fixed (quoteAudit800)
open OppermannP2.CoupledLattice.Packed.Extended (State auditedRun auditedRun_join seedState)

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 20000000
set_option Elab.async false

namespace Fixed800Lane3088End3272

def state : State := ⟨⟨sharedWord% "Fixed800State3272-hard-up.bin", sharedWord% "Fixed800State3272-hard-neg.bin"⟩,
  ⟨sharedWord% "Fixed800State3272-mark-up.bin", sharedWord% "Fixed800State3272-mark-neg.bin"⟩,
  sharedWord% "Fixed800State3272-carry.bin"⟩

theorem batch :
    auditedRun quoteAudit800 reference lastLattice 0 3264 Fixed800Lane3088End3264.state 8 = some state :=
  packedCheck% "extended groups 3264–3272 and their shared quotes"

theorem checked :
    auditedRun quoteAudit800 reference lastLattice 0 3088 Fixed800Anchor3088.state 184 = some state :=
  @auditedRun_join quoteAudit800 reference lastLattice 0
    3088 176 8 Fixed800Anchor3088.state Fixed800Lane3088End3264.state state Fixed800Lane3088End3264.checked batch

end Fixed800Lane3088End3272
