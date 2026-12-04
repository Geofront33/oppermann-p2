module

public import LegendreP2.Initial

@[expose] public section

namespace LegendreP2.Initial
open FiniteCheck

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private noncomputable def anchors := primeGapTree% (include_str ".."/"initial-data"/"global.cert")
private noncomputable def inverse := primeGapInverse% (include_str ".."/"initial-data"/"global.cert")

theorem upper_global : PrimeWindow 1000000 67108864 256 :=
  verify_window _ _ _ 13 anchors inverse (by decide) (Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr (by decide +kernel)))
    (by decide +kernel) (by decide +kernel)

theorem global_window : PrimeWindow 0 67108864 256 := by
  intro t ht hhi
  by_cases h : t < 1000000
  · obtain ⟨q,hq,hl,hu⟩ := million_window t ht h
    exact ⟨q,hq,hl,by omega⟩
  · exact upper_global t (by omega) hhi

#print axioms global_window
end LegendreP2.Initial
