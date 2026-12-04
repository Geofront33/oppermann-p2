import OppermannP2.Analytic.AdaptivePairProfileBank
import OppermannP2.Analytic.AdaptivePairProfilesPilot
import OppermannP2.Analytic.AdaptivePairProfilesPlain
import OppermannP2.Analytic.AdaptivePairProfilesPenalty
import OppermannP2.Analytic.AdaptivePairProfilesStrong
import OppermannP2.Analytic.AdaptivePairProfilesHalf

/-! Read the ordinary and deficit-weighted D9 support checkpoints. -/
namespace OppermannP2.AdaptivePairProfileTables

open AdaptivePairProfileBank
open AdaptiveProfileSeeds (ordinaryCoefficients)

set_option maxHeartbeats 0
set_option maxRecDepth 60000
set_option exponentiation.threshold 10000000

noncomputable def ordinary (penalty : Bool) (k : Fin 15) :
    Bank penalty ordinaryCoefficients (AdaptivePairProfiles.input (k.val+1)) :=
  match penalty, k with
  | false, ⟨0,_⟩ => pairBank% OppermannP2.AdaptivePairProfilesPilot.Plain
  | false, ⟨1,_⟩ => pairBank% OppermannP2.AdaptivePairProfilesPlain.Slack02
  | false, ⟨2,_⟩ => pairBank% OppermannP2.AdaptivePairProfilesPlain.Slack03
  | false, ⟨3,_⟩ => pairBank% OppermannP2.AdaptivePairProfilesPlain.Slack04
  | false, ⟨4,_⟩ => pairBank% OppermannP2.AdaptivePairProfilesPlain.Slack05
  | false, ⟨5,_⟩ => pairBank% OppermannP2.AdaptivePairProfilesPlain.Slack06
  | false, ⟨6,_⟩ => pairBank% OppermannP2.AdaptivePairProfilesPlain.Slack07
  | false, ⟨7,_⟩ => pairBank% OppermannP2.AdaptivePairProfilesPlain.Slack08
  | false, ⟨8,_⟩ => pairBank% OppermannP2.AdaptivePairProfilesPlain.Slack09
  | false, ⟨9,_⟩ => pairBank% OppermannP2.AdaptivePairProfilesPlain.Slack10
  | false, ⟨10,_⟩ => pairBank% OppermannP2.AdaptivePairProfilesPlain.Slack11
  | false, ⟨11,_⟩ => pairBank% OppermannP2.AdaptivePairProfilesPlain.Slack12
  | false, ⟨12,_⟩ => pairBank% OppermannP2.AdaptivePairProfilesPlain.Slack13
  | false, ⟨13,_⟩ => pairBank% OppermannP2.AdaptivePairProfilesPlain.Slack14
  | false, ⟨14,_⟩ => pairBank% OppermannP2.AdaptivePairProfilesPlain.Slack15
  | true, ⟨0,_⟩ => pairBank% OppermannP2.AdaptivePairProfilesPilot.Penalized
  | true, ⟨1,_⟩ => pairBank% OppermannP2.AdaptivePairProfilesPenalty.Slack02
  | true, ⟨2,_⟩ => pairBank% OppermannP2.AdaptivePairProfilesPenalty.Slack03
  | true, ⟨3,_⟩ => pairBank% OppermannP2.AdaptivePairProfilesPenalty.Slack04
  | true, ⟨4,_⟩ => pairBank% OppermannP2.AdaptivePairProfilesPenalty.Slack05
  | true, ⟨5,_⟩ => pairBank% OppermannP2.AdaptivePairProfilesPenalty.Slack06
  | true, ⟨6,_⟩ => pairBank% OppermannP2.AdaptivePairProfilesPenalty.Slack07
  | true, ⟨7,_⟩ => pairBank% OppermannP2.AdaptivePairProfilesPenalty.Slack08
  | true, ⟨8,_⟩ => pairBank% OppermannP2.AdaptivePairProfilesPenalty.Slack09
  | true, ⟨9,_⟩ => pairBank% OppermannP2.AdaptivePairProfilesPenalty.Slack10
  | true, ⟨10,_⟩ => pairBank% OppermannP2.AdaptivePairProfilesPenalty.Slack11
  | true, ⟨11,_⟩ => pairBank% OppermannP2.AdaptivePairProfilesPenalty.Slack12
  | true, ⟨12,_⟩ => pairBank% OppermannP2.AdaptivePairProfilesPenalty.Slack13
  | true, ⟨13,_⟩ => pairBank% OppermannP2.AdaptivePairProfilesPenalty.Slack14
  | true, ⟨14,_⟩ => pairBank% OppermannP2.AdaptivePairProfilesPenalty.Slack15
  | _, ⟨n+15, hn⟩ => False.elim (by omega)

noncomputable def strong (penalty : Bool) (k : Fin 2) :
    Bank penalty AdaptivePairProfilesStrong.coefficients (AdaptivePairProfilesStrong.input (k.val+1)) :=
  match penalty, k with
  | false, ⟨0,_⟩ => pairBank% OppermannP2.AdaptivePairProfilesStrong.PlainSlack01
  | false, ⟨1,_⟩ => pairBank% OppermannP2.AdaptivePairProfilesStrong.PlainSlack02
  | true, ⟨0,_⟩ => pairBank% OppermannP2.AdaptivePairProfilesStrong.PenaltySlack01
  | true, ⟨1,_⟩ => pairBank% OppermannP2.AdaptivePairProfilesStrong.PenaltySlack02
  | _, ⟨n+2, hn⟩ => False.elim (by omega)

noncomputable def half :
    Bank true AdaptivePairProfilesHalf.coefficients AdaptivePairProfilesHalf.input :=
  pairBank% OppermannP2.AdaptivePairProfilesHalf

end OppermannP2.AdaptivePairProfileTables
