module

public import LegendreP2.GreavesFirstAgreement
public import LegendreP2.GreavesFirstHard7

@[expose] public section

namespace LegendreP2.Greaves.First
open FiniteSieve Simd
set_option maxRecDepth 100000
set_option maxHeartbeats 800000

theorem hard_trace : hardAdvance 0 576 startWords=some Hard7.output := by
  have h0 := Hard0.transition
  have h1 := @hardAdvance_join 0 72 72 startWords Hard0.output Hard1.output h0 Hard1.transition
  have h2 := @hardAdvance_join 0 144 72 startWords Hard1.output Hard2.output h1 Hard2.transition
  have h3 := @hardAdvance_join 0 216 72 startWords Hard2.output Hard3.output h2 Hard3.transition
  have h4 := @hardAdvance_join 0 288 72 startWords Hard3.output Hard4.output h3 Hard4.transition
  have h5 := @hardAdvance_join 0 360 72 startWords Hard4.output Hard5.output h4 Hard5.transition
  have h6 := @hardAdvance_join 0 432 72 startWords Hard5.output Hard6.output h5 Hard6.transition
  have h7 := @hardAdvance_join 0 504 72 startWords Hard6.output Hard7.output h6 Hard7.transition
  exact h7

theorem hard_words_agree : Agrees words shortTop (strideTable 4 hardTable) Hard7.output :=
  hard_final hard_trace

private theorem read_neg {t : Table} {w : Packed.Pair}
    (ag : Agrees words shortTop (strideTable 4 t) w) :
    t.neg 0= -(SimdWords.digit w.b 0:ℤ) := by
  have h := (ag 0 (by decide)).2
  exact h

theorem base_negative : hardTable.neg 0 = -356203024073 := by
  have value : SimdWords.digit Hard7.output.b 0=356203024073 := by decide +kernel
  exact (@read_neg hardTable Hard7.output hard_words_agree).trans (congrArg (fun x : ℕ=> -(x:ℤ)) value)

end LegendreP2.Greaves.First
