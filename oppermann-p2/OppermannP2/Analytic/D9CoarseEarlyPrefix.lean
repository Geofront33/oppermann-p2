import OppermannP2.Analytic.D9CoarseConstructed

/-! The common early-modulus prefix has a constant price, so its entire
contribution is a single multiplication. -/

namespace OppermannP2.D9CoarseProfile

open Finset BrunBudget D9Terminal

theorem constructedMethod_early {entries : Array PowerEntry} {lookup : ℤ → ℕ}
    {decode : Array ℕ → Method} {words : Array (Array ℕ)} {skip i r height : ℕ}
    (inside : r < skip) (fits : skip ≤ (height-1)/2+1-(i+22)) :
    constructedMethod entries lookup decode words skip i r (4*height)=.early := by
  have bound : 43+2*(r+i)+2 ≤ height := by omega
  simp [constructedMethod,inside,Method.legalShape,bound,Method.withRegistry]

def markedWordWithEarly (anchor : Anchor) (i j skip : ℕ) (density : ℕ → ℕ)
    (methods : ℕ → Method) : ℕ :=
  let normal := normalizationWord anchor
  let prime := D9TerminalFirst.primeDensityWord i
  productWord (markWord anchor i) (skip*productWord normal 1+
    ((List.range' skip (lastBit j+1-skip)).map fun r =>
      productWord normal ((methods r).word (density r) prime)).sum)

theorem markedWordWithEarly_eq {anchor : Anchor} {i j skip : ℕ} {density : ℕ → ℕ}
    {methods : ℕ → Method} (fits : skip ≤ lastBit j+1) (early : ∀ r < skip, methods r=.early) :
    markedWordWithEarly anchor i j skip density methods=markedWord anchor i j density methods := by
  let debit (r : ℕ) := productWord (normalizationWord anchor)
    ((methods r).word (density r) (D9TerminalFirst.primeDensityWord i))
  let fixed := productWord (normalizationWord anchor) 1
  have interval : Icc 0 (lastBit j)=Ico 0 (lastBit j+1) := by
    ext r
    simp only [mem_Icc,mem_Ico]
    omega
  have low : (∑ r ∈ Ico 0 skip, debit r)=skip*fixed := calc
    _ = ∑ _r ∈ Ico 0 skip, fixed := by
      apply sum_congr rfl
      intro r hr
      simp only [debit,early r (mem_Ico.mp hr).2,Method.word,fixed]
    _ = _ := by simp
  have high : (∑ r ∈ Ico skip (lastBit j+1), debit r)=
      ((List.range' skip (lastBit j+1-skip)).map debit).sum := by
    rw [←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1,Nat.add_sub_of_le fits]
  unfold markedWord markedWordWithEarly
  change productWord (markWord anchor i) (skip*fixed+
    ((List.range' skip (lastBit j+1-skip)).map debit).sum)=
      productWord (markWord anchor i) (∑ r∈Icc 0 (lastBit j),debit r)
  rw [interval, ← sum_Ico_consecutive debit (Nat.zero_le _) fits,low,high]

#print axioms constructedMethod_early
#print axioms markedWordWithEarly_eq

end OppermannP2.D9CoarseProfile
