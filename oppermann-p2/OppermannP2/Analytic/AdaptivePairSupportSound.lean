import OppermannP2.Analytic.AdaptivePairSupportReadout
import OppermannP2.Analytic.AdaptivePairError
import OppermannP2.Analytic.AdaptivePairD6Support

/-! Read the selected support mode in each terminal bin, and transfer
each exact word to the count of actual moduli. -/

namespace OppermannP2.AdaptivePairSupportReadout

open Finset Real
open AdaptivePairCandidates (Candidate entry)
open AdaptivePairProfileTables (ordinary strong half)
open AdaptivePairError (cut brackets)
open AdaptivePairOrders (orders width)
open AdaptivePairSpatialData (atBin)
open AdaptiveLaneDensity (bin)
open HalfTable.Packed (read)
open BrunBudget (value fractionWord)

attribute [local irreducible] ordinary strong half

set_option maxHeartbeats 400000 in
set_option maxRecDepth 60000 in
theorem count (root : ExplicitPrimeEstimates.ThetaRoot) {c : Candidate} {k B kind w : ℕ}
    (lo : 47 ≤ c.p) (hi : c.p ≤ 61) (fit : c.level < width) (hB : k ≤ B)
    (large : 15 ≤ B-k) (level : c.level ≤ 4*B)
    (valid : readout c k kind = some w) :
    ((bin (AdaptiveReplay.rows (orders c.penalty16) (cut c.p) false c.level) (B-k)).card:ℝ) ≤
      value w*((2^(B-k):ℕ):ℝ) := by
  have caps : cut c.p ≤ 248 := by unfold cut; omega
  let rows := AdaptiveReplay.rows (orders c.penalty16) (cut c.p)
  have bracket : AdaptiveSupport.Brackets (HalfTable.quarterPrefix (cut c.p)) rows :=
    brackets root c.penalty16 lo hi
  have kindCap : kind ≤ 3 := by
    by_contra! big
    obtain ⟨d, rfl⟩ : ∃ d, kind = d+4 := ⟨kind-4,by omega⟩
    simp only [readout, reduceCtorEq] at valid
  rcases kind with _ | (_ | (_ | (_ | d)))
  · by_cases kc : 1 ≤ k ∧ k ≤ 15
    · let index : Fin 15 := ⟨k-1,by omega⟩
      let book := ordinary c.penalty16 index
      have term := AdaptivePairProfiles.support (penalty:=c.penalty16)
        (v:=cut c.p) (j:=c.level) (w:=book.read c.p) root (k:=index.val+1)
        (Nat.succ_pos _) (Nat.succ_le_of_lt index.isLt) caps (book.checked lo hi) false fit
      have idx : index.val+1 = k := Nat.sub_add_cancel kc.1
      have e : read (book.read c.p) false c.level = w := by
        simpa only [readout, dite_eq_left kc, Option.some.injEq] using valid
      let H (j : ℕ) := AdaptiveSupport.profileWeight (fun p => (p:ℝ)⁻¹)
        (DeficitSupport.slackPrice 0 j) c.level (rows false c.level)
      have bound : H k ≤ AdaptiveWords.profileValue w := calc
        _ = H (index.val+1) := congrArg H idx.symm
        _ ≤ AdaptiveWords.profileValue (read (book.read c.p) false c.level) := term
        _ = _ := congrArg AdaptiveWords.profileValue e
      exact AdaptiveLaneDensity.of_profile (fun _ hp => (HalfTable.mem_quarterPrefix.mp hp).1)
        bracket false hB level w bound
    · simp only [readout, dite_eq_right kc, reduceCtorEq] at valid
  · by_cases halfMode : c.penalty16 = true ∧ k = 3
    · obtain ⟨tag,rfl⟩ := halfMode
      have term := AdaptivePairProfilesHalf.support (v:=cut c.p) (j:=c.level) (w:=half.read c.p)
        root caps (half.checked lo hi) false fit
      have lower := AdaptivePairDensity.deficit (brackets root true lo hi) false false hB
        level (read (half.read c.p) false c.level) term
      have e : read (half.read c.p) false c.level <<< 6 = w := by
        simpa only [readout, tag, true_and, ite_true, Option.some.injEq] using valid
      change _ ≤ value (read (half.read c.p) false c.level <<< 6)*_ at lower
      rw [e] at lower
      simpa only [tag] using lower
    · simp only [readout, halfMode, ite_false, reduceCtorEq] at valid
  · by_cases kc : 1 ≤ k ∧ k ≤ 2
    · let index : Fin 2 := ⟨k-1,by omega⟩
      let book := strong c.penalty16 index
      have term := AdaptivePairProfilesStrong.support (penalty:=c.penalty16)
        (v:=cut c.p) (j:=c.level) (w:=book.read c.p) root (k:=index.val+1)
        (Nat.succ_pos _) (Nat.succ_le_of_lt index.isLt) caps (book.checked lo hi) false fit
      have idx : index.val+1 = k := Nat.sub_add_cancel kc.1
      let H (j : ℕ) := AdaptiveSupport.profileWeight (AdaptiveMoments.weight true)
        (DeficitSupport.slackPrice (AdaptiveProfileSeeds.rate true) j) c.level (rows false c.level)
      have bound : H k ≤ AdaptiveWords.profileValue (read (book.read c.p) false c.level) :=
        (congrArg H idx.symm).le.trans term
      have e : read (book.read c.p) false c.level <<< (4*k) = w := by
        simpa only [readout, dite_eq_left kc, Option.some.injEq] using valid
      have lower := AdaptivePairDensity.deficit bracket true false hB level
        (read (book.read c.p) false c.level) bound
      change _ ≤ value (read (book.read c.p) false c.level <<< (4*k))*_ at lower
      rwa [e] at lower
    · simp only [readout, dite_eq_right kc, reduceCtorEq] at valid
  · have e : fractionWord 623 1000 = w := by simpa only [readout,Option.some.injEq] using valid
    have raw := AdaptivePairD6Support.squarefree_count (j:=c.level) bracket false (r:=B-k) large
    have cr : (0.623:ℝ) ≤ value w := by
      rw [← e, show (0.623:ℝ)=623/1000 by norm_num]
      simpa only [Nat.cast_ofNat] using BrunBudget.fractionWord_sound 623 1000 (by decide)
    exact raw.trans (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      mul_le_mul_of_nonneg_right cr (by positivity : 0 ≤ (2:ℝ)^(B-k)))

  · omega

end OppermannP2.AdaptivePairSupportReadout
