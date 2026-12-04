import OppermannP2.Analytic.HighMarkedHarmonicNoPsi

/-! Reading the high marked sum directly from a packed upper word. -/

namespace OppermannP2.HighMarkedHarmonicNoPsi

open Finset LegendreP2 BrunBudget HighMarkedRosser
open Rosser.Groups.VectorWords (Words)

private def fastWord (upper i : ℕ) : ℕ :=
  let index := Rosser.Groups.VectorWords.rev ScoredSieve.Model.levels (HighMarkedHarmonic.level i)
  let error := ceilDiv (FiniteSieve.SimdWords.digit upper index) 32
  harmonicWord 7062 (16*i) (16*(i+1)) error

def checkedRowSum (upper start count : ℕ) : ℕ :=
  (List.range' start count).foldl (fun total i => total+fastWord upper i) 0

theorem checkedRowSum_eq (snapshot : Words) {upper : ℕ} (he : snapshot.side true = upper)
    (start count : ℕ) :
    checkedRowSum upper start count = ∑ i ∈ Ico start (start+count), mainWord snapshot i := by
  have point (i : ℕ) : mainWord snapshot i = fastWord upper i := by
    unfold mainWord fastWord errorWord Rosser.Groups.VectorWords.Words.cell
    rw [he]
  unfold checkedRowSum
  rw [← List.toFinset_range'_1, List.sum_toFinset _ List.nodup_range']
  simp only [point, List.sum_eq_foldl_nat, List.foldl_map]

theorem checkedRowSum_append (snapshot : Words) {upper : ℕ} (he : snapshot.side true = upper)
    (start left right : ℕ) :
    checkedRowSum upper start (left+right) =
      checkedRowSum upper start left + checkedRowSum upper (start+left) right := by
  rw [checkedRowSum_eq snapshot he,checkedRowSum_eq snapshot he,checkedRowSum_eq snapshot he]
  simpa only [Nat.add_assoc] using
    (Finset.sum_Ico_consecutive (mainWord snapshot) (Nat.le_add_right start left)
      (Nat.le_add_right (start+left) right)).symm

theorem checkedRowSum_append_eq (snapshot : Words) {upper : ℕ} (he : snapshot.side true = upper)
    (start left right a b c : ℕ)
    (before : checkedRowSum upper start left = a) (later : checkedRowSum upper (start+left) right = b)
    (sum : a+b = c) : checkedRowSum upper start (left+right) = c :=
  (checkedRowSum_append snapshot he start left right).trans ((congrArg₂ Nat.add before later).trans sum)

#print axioms checkedRowSum_eq

end OppermannP2.HighMarkedHarmonicNoPsi
