import OppermannP2.Analytic.AdaptiveHalfMomentChecks1
import OppermannP2.Analytic.AdaptiveHalfMomentChecks2
import OppermannP2.Analytic.AdaptiveHalfMomentChecks3
import OppermannP2.Analytic.AdaptiveHalfMomentChecks4
import OppermannP2.Analytic.AdaptiveHalfMomentChecks5
import OppermannP2.Analytic.AdaptiveHalfMomentChecks6
import OppermannP2.Analytic.AdaptiveHalfMomentChecks7
import OppermannP2.Analytic.AdaptiveHalfMomentChecks8

/-! Finite moment readout and a computationally cheap replacement
for filtered prime enumeration in the profile replay. -/
namespace OppermannP2.AdaptiveHalfMoments

open AdaptiveFiniteMoments AdaptiveSmallMoments

def table : Array ℕ := #[
  30175, 39910, 61541, 77361,
  114435, 154908, 199487, 312085,
  389137, 580331, 798576, 1070506,
  1551807, 2042816, 2991944, 4089433,
  5578893, 7982400, 10774377, 15136452,
  21205184, 29316646, 40976006, 56733488,
  79978963, 110492061, 153376941, 215457640,
  301661286, 413835198, 582757325, 807968542,
  1127900645, 1583984190, 2204063105, 3079120002,
  4290997867, 5981692744, 8382296706, 11644384824,
  16315095274, 22810446482, 31735618791, 44569219021,
  62053850564, 86963735879, 121306161842, 170030303145
]

def proposal (v : ℕ) : ℕ := table[v-41]?.getD 0

private theorem proposal_checked {v : ℕ} (lo : 41 ≤ v) (hi : v ≤ 88) :
    bitmapFiniteMoment v false = proposal v := by
  interval_cases v
  · exact half41
  · exact half42
  · exact half43
  · exact half44
  · exact half45
  · exact half46
  · exact half47
  · exact half48
  · exact half49
  · exact half50
  · exact half51
  · exact half52
  · exact half53
  · exact half54
  · exact half55
  · exact half56
  · exact half57
  · exact half58
  · exact half59
  · exact half60
  · exact half61
  · exact half62
  · exact half63
  · exact half64
  · exact half65
  · exact half66
  · exact half67
  · exact half68
  · exact half69
  · exact half70
  · exact half71
  · exact half72
  · exact half73
  · exact half74
  · exact half75
  · exact half76
  · exact half77
  · exact half78
  · exact half79
  · exact half80
  · exact half81
  · exact half82
  · exact half83
  · exact half84
  · exact half85
  · exact half86
  · exact half87
  · exact half88

/-- Half-deficit mass word with exact certified finite moments. -/
def fastMass (v : ℕ) : ℕ :=
  if 40 < v ∧ v ≤ 88 then finiteWord v false (proposal v) else archiveMass v false

theorem fastMass_eq (v : ℕ) : fastMass v = archiveMass v false := by
  unfold fastMass
  split_ifs with hit
  · exact (archiveMass_eq_of_bitmap hit.1 hit.2 false (proposal_checked (by omega) hit.2)).symm
  · rfl

end OppermannP2.AdaptiveHalfMoments
