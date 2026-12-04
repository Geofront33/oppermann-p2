module

public import LegendreP2.BuchstabFineData
public import LegendreP2.BuchstabCachedLevels

@[expose] public section

namespace LegendreP2.BuchstabTwoCut.Fine.Data
open FiniteSieve Greaves

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
set_option exponentiation.threshold 30000 in
theorem packed_eq (i : ℕ) (hi : i<23) : packed i=BuchstabCache.snapshot i := by
  interval_cases i <;> rfl

theorem accurate : Accurate table := by
  intro i hi s hs
  have a := BuchstabCache.agree i hi s hs
  rw [←packed_eq i hi] at a
  obtain ⟨l,r⟩ := cells i s
  exact ⟨a.1.trans l.symm,a.2.trans r.symm⟩

end LegendreP2.BuchstabTwoCut.Fine.Data
