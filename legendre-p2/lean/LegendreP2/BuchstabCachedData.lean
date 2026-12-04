module

public import LegendreP2.GreavesFirstAgreement
public import LegendreP2.GreavesFirstHard7
public import LegendreP2.GreavesFirstPrices
public meta import LegendreP2.GreavesFirstPrices

@[expose] public section

set_option compiler.relaxedMetaCheck true

namespace LegendreP2.Greaves.BuchstabCache
open First FiniteSieve Simd
open Packed (Pair)
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

private theorem first504 : hardAdvance 0 504 startWords=some Hard6.output := by
  have h1 := @hardAdvance_join 0 72 72 startWords Hard0.output Hard1.output Hard0.transition Hard1.transition
  have h2 := @hardAdvance_join 0 144 72 startWords Hard1.output Hard2.output h1 Hard2.transition
  have h3 := @hardAdvance_join 0 216 72 startWords Hard2.output Hard3.output h2 Hard3.transition
  have h4 := @hardAdvance_join 0 288 72 startWords Hard3.output Hard4.output h3 Hard4.transition
  have h5 := @hardAdvance_join 0 360 72 startWords Hard4.output Hard5.output h4 Hard5.transition
  exact @hardAdvance_join 0 432 72 startWords Hard5.output Hard6.output h5 Hard6.transition

theorem hard544 : hardAdvance 0 544 startWords=some Hard7.state40 :=
  @hardAdvance_join 0 504 40 startWords Hard6.output Hard7.state40 first504 Hard7.joined40
theorem hard560 : hardAdvance 0 560 startWords=some Hard7.state56 :=
  @hardAdvance_join 0 504 56 startWords Hard6.output Hard7.state56 first504 Hard7.joined56
theorem hard576 : hardAdvance 0 576 startWords=some Hard7.output :=
  @hardAdvance_join 0 504 72 startWords Hard6.output Hard7.output first504 Hard7.transition

def extra (i : ℕ) : List Group :=
  ((narrow.take (min (2*(i-2)) 8)).map Descriptor.group) ++ broader.take (i-6)

private def added (i : ℕ) : List Group :=
  if i ≤ 6 then ((compactNarrow.drop (2*(i-3))).take 2).map Descriptor.group
  else (broader.drop (i-7)).take 1

private theorem extra_append {i : ℕ} (lo : 3≤ i) (hi : i ≤ 22) :
    extra i=extra (i-1)++added i := by
  unfold extra
  rw [compactNarrow_eq]
  interval_cases i <;> rfl

def Traced (i : ℕ) (w : Pair) := stages shortTop (extra i) Hard7.output=some w

private theorem initial : Traced 2 Hard7.output := rfl

private theorem next_state {i : ℕ} {w v : Pair} (lo : 3≤ i) (hi : i ≤ 22)
    (prev : Traced (i-1) w) (h : stages shortTop (added i) w=some v) : Traced i v := by
  unfold Traced stages at prev ⊢
  rw [extra_append lo hi,List.foldlM_append,prev]
  exact h

open Lean Meta Elab Term in
elab "buchstabStage% " k:num " from " prev:term : term => do
  let input ← elabTerm prev (some (mkConst ``Pair))
  let fields ← withTransparency .all (whnf input)
  let #[lo,hi] := fields.getAppArgs | throwError "expected two packed fields"
  let some a ← getNatValue? lo | throwError "positive field must be a literal"
  let some b ← getNatValue? hi | throwError "negative field must be a literal"
  let some w := stages shortTop (added k.getNat) ⟨a,b⟩ | throwError "field guard failed"
  return mkApp2 (mkConst ``Pair.mk) (mkNatLit w.a) (mkNatLit w.b)

noncomputable def state3 : Pair := buchstabStage% 3 from Hard7.output
theorem trace3 : Traced 3 state3 :=
  next_state (by decide) (by decide) initial (by rfl)

noncomputable def state4 : Pair := buchstabStage% 4 from state3
theorem trace4 : Traced 4 state4 :=
  next_state (by decide) (by decide) trace3 (by rfl)

noncomputable def state5 : Pair := buchstabStage% 5 from state4
theorem trace5 : Traced 5 state5 :=
  next_state (by decide) (by decide) trace4 (by rfl)

noncomputable def state6 : Pair := buchstabStage% 6 from state5
theorem trace6 : Traced 6 state6 :=
  next_state (by decide) (by decide) trace5 (by rfl)

noncomputable def state7 : Pair := buchstabStage% 7 from state6
theorem trace7 : Traced 7 state7 :=
  next_state (by decide) (by decide) trace6 (by rfl)

noncomputable def state8 : Pair := buchstabStage% 8 from state7
theorem trace8 : Traced 8 state8 :=
  next_state (by decide) (by decide) trace7 (by rfl)

noncomputable def state9 : Pair := buchstabStage% 9 from state8
theorem trace9 : Traced 9 state9 :=
  next_state (by decide) (by decide) trace8 (by rfl)

noncomputable def state10 : Pair := buchstabStage% 10 from state9
theorem trace10 : Traced 10 state10 :=
  next_state (by decide) (by decide) trace9 (by rfl)

noncomputable def state11 : Pair := buchstabStage% 11 from state10
theorem trace11 : Traced 11 state11 :=
  next_state (by decide) (by decide) trace10 (by rfl)

noncomputable def state12 : Pair := buchstabStage% 12 from state11
theorem trace12 : Traced 12 state12 :=
  next_state (by decide) (by decide) trace11 (by rfl)

noncomputable def state13 : Pair := buchstabStage% 13 from state12
theorem trace13 : Traced 13 state13 :=
  next_state (by decide) (by decide) trace12 (by rfl)

noncomputable def state14 : Pair := buchstabStage% 14 from state13
theorem trace14 : Traced 14 state14 :=
  next_state (by decide) (by decide) trace13 (by rfl)

noncomputable def state15 : Pair := buchstabStage% 15 from state14
theorem trace15 : Traced 15 state15 :=
  next_state (by decide) (by decide) trace14 (by rfl)

noncomputable def state16 : Pair := buchstabStage% 16 from state15
theorem trace16 : Traced 16 state16 :=
  next_state (by decide) (by decide) trace15 (by rfl)

noncomputable def state17 : Pair := buchstabStage% 17 from state16
theorem trace17 : Traced 17 state17 :=
  next_state (by decide) (by decide) trace16 (by rfl)

noncomputable def state18 : Pair := buchstabStage% 18 from state17
theorem trace18 : Traced 18 state18 :=
  next_state (by decide) (by decide) trace17 (by rfl)

noncomputable def state19 : Pair := buchstabStage% 19 from state18
theorem trace19 : Traced 19 state19 :=
  next_state (by decide) (by decide) trace18 (by rfl)

noncomputable def state20 : Pair := buchstabStage% 20 from state19
theorem trace20 : Traced 20 state20 :=
  next_state (by decide) (by decide) trace19 (by rfl)

noncomputable def state21 : Pair := buchstabStage% 21 from state20
theorem trace21 : Traced 21 state21 :=
  next_state (by decide) (by decide) trace20 (by rfl)

noncomputable def state22 : Pair := buchstabStage% 22 from state21
theorem trace22 : Traced 22 state22 :=
  next_state (by decide) (by decide) trace21 (by rfl)

noncomputable def snapshot (i : ℕ) : Pair :=
  [Hard7.state40, Hard7.state56, Hard7.output, state3, state4, state5, state6, state7, state8, state9, state10, state11, state12, state13, state14, state15, state16, state17, state18, state19, state20, state21, state22].getD i ⟨0,0⟩

theorem trace_extra {i : ℕ} (lo : 2≤ i) (hi : i < 23) : Traced i (snapshot i) := by
  interval_cases i
  · exact initial
  · exact trace3
  · exact trace4
  · exact trace5
  · exact trace6
  · exact trace7
  · exact trace8
  · exact trace9
  · exact trace10
  · exact trace11
  · exact trace12
  · exact trace13
  · exact trace14
  · exact trace15
  · exact trace16
  · exact trace17
  · exact trace18
  · exact trace19
  · exact trace20
  · exact trace21
  · exact trace22

end LegendreP2.Greaves.BuchstabCache
