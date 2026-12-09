import PrimeSingletonCuts1077
import ShiftedAddressesFromVolume

/-! The one-seam comparison uses any subset of the physical long columns.
This applies the low mark filter before taking the absolute value. -/

namespace OppermannP2.PrimeSingletonMask1077

open Finset Real
open TentTailCount (reference logReference cutoff)
open LegendreP2.FullScore (Cell)
open LegendreP2.Comparison (Bounded)
open HeadTailFoldTransport (headKey topKey)
open EulerScoreLaw (law)
open ScoreSievePhysicalAxes ScoreSievePhysicalPackets ScoreSievePhysical ScoreSieveWordMasks
open ScoreSieveShiftedAssembly ScoreSieveCoprime
open HeadTailPhysicalCuts HeadTailFoldWheel HeadTailBoxKernel
open HeadTailAddresses hiding addressLimit_eq ordinary_keys
open ShiftedAddresses (addressLimit_eq ordinary_keys_of_volume volume_lower)
open ShiftedActualProjection
open ShiftedLowSplit1230 (headShortCoordinates head_short_word)
open ShiftedExceptional1230 (boundary)
open ShiftedTailTransport (comparisonAddressSize)
open private point_read_at from ShiftedTailTransport
open ShiftedSingletonTensor1230 (head_row_valid head_col_valid HeadCuts headGuard headTest headTests headPayoff)
open scoped Classical

noncomputable section

private def headClip (n q : ℕ) : ℕ := min (addressLimit n-2) q

private theorem head_clip_fit {n : ℕ} (height : 124 ≤ logReference n) (q : ℕ) :
    headClip n q+1 < addressLimit n := by
  have D := addressLimit_eq (n:=n) (le_trans (by norm_num) height)
  have bound := min_le_left (addressLimit n-2) q
  unfold headClip
  omega

private theorem head_clip_eq {n q : ℕ} (height : 124 ≤ logReference n) (small : q < keyLimit n) :
    headClip n q=q := by
  unfold headClip
  rw [addressLimit_eq (le_trans (by norm_num) height)]
  exact min_eq_right (by omega)

private def headRowSign (m : ℕ) : ℝ := (-1:ℝ)^m.primeFactors.card
private def headColSign (n c : ℕ) : ℝ :=
  markCoefficient (reference n) (mark n c)*(-1:ℝ)^(c.primeFactors∩ordinarySet (reference n)).card

private theorem head_col_sign_abs {n c : ℕ} {terminal : ℕ → ℤ} {k : Cell}
    (height : 124 ≤ logReference n) (large : 3 ≤ cutoff n) (hc : c∈longCoordinatesAt n boundary terminal k) :
    |headColSign n c| ≤ 0.896 := by
  unfold headColSign
  simp only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,mul_one]
  rcases mem_insert.mp (head_col_valid large hc).2.1 with unit | marked
  · norm_num [markCoefficient,unit]
  · have nonunit := (mem_markedPrimes.mp marked).1.ne_one
    obtain ⟨p,hi⟩ := markWeight_bounds (by linarith only [height]) marked
    rw [markCoefficient,ite_eq_right nonunit,abs_neg,abs_of_pos p]
    exact hi.trans (by norm_num)

private theorem head_key_exact {n m : ℕ} {terminal : ℕ → ℤ} {k : Cell}
    (theta : LegendreP2.DyadicPrimeMass.Theta4) (height : 124 ≤ logReference n) (large : 3 ≤ cutoff n)
    (choices : ∀ p∈ordinarySet (reference n),∃ w>0,(terminal p,w)∈law p)
    (hm : m∈headShortCoordinates n boundary terminal k) :
    headClip n (actualKey terminal m)=actualKey terminal m ∧ headKey terminal m=actualKey terminal m := by
  have word := head_short_word hm
  have ordinary := row_word_prime (head_row_valid large hm).1 (show m∈rowWord m by simp [word])
  refine ⟨head_clip_eq height (ordinary_keys_of_volume (volume_lower theta height).le choices m ordinary),?_⟩
  rw [headKey,word]
  rfl

private theorem head_col_key_exact {n c : ℕ} {terminal : ℕ → ℤ}
    (theta : LegendreP2.DyadicPrimeMass.Theta4) (height : 124 ≤ logReference n)
    (choices : ∀ p∈ordinarySet (reference n),∃ w>0,(terminal p,w)∈law p) :
    headClip n (topKey n terminal c)=topKey n terminal c := by
  have kp : 0 < keyLimit n := Nat.ceil_pos.mpr (by linarith only [height])
  exact head_clip_eq height (HeadTailLowCuts.seam_addresses (mid:=columnWord n c) kp
    (fun p hp => ordinary_keys_of_volume (volume_lower theta height).le choices p (mem_col_word.mp hp).2)).1

def headFoldOn (n A B : ℕ) (terminal : ℕ → ℤ) (k : Cell) (C : HeadCuts n) (I : Finset ℕ) (e : ℕ) : ℝ :=
  ∑ a∈dividedAxis (headShortCoordinates n boundary terminal k) e,
    ∑ b∈dividedAxis I e, headPayoff n A B terminal C (e*a) (e*b)

/-- Rank parity affects only the column endpoints. The marked coefficient
is therefore bounded by `0.896` on one common axis. -/
theorem head_fold_on_bound {n A B e : ℕ} {terminal : ℕ → ℤ} {k : Cell}
    (theta : LegendreP2.DyadicPrimeMass.Theta4) (height : 124 ≤ logReference n)
    (large : 3 ≤ cutoff n) (ep : 0 < e) (choices : ∀ p∈ordinarySet (reference n),∃ w>0,(terminal p,w)∈law p)
    (C : HeadCuts n) (I : Finset ℕ) (inside : I ⊆ longCoordinatesAt n boundary terminal k)
    {S : ℝ} (S0 : 0 ≤ S)
    (raw : Bounded (dividedAxis (headShortCoordinates n boundary terminal k) e)
      (dividedAxis I e)
      (fun a b => (ScoreSieveOddTent.discrepancy (B-A) A ((e*a)*(e*b)):ℂ)) S) :
    |headFoldOn n A B terminal k C I e| ≤ 0.896*(headFee e (comparisonCost (comparisonAddressSize n))*S) := by
  let R := dividedAxis (headShortCoordinates n boundary terminal k) e
  let T := dividedAxis I e
  let K (a b : ℕ) : ℂ := (ScoreSieveOddTent.discrepancy (B-A) A ((e*a)*(e*b)):ℂ)
  let x (a : ℕ) := headClip n (actualKey terminal (e*a))
  let seam (b : ℕ) := headClip n (topKey n terminal (e*b))
  let kr (a : ℕ) := binRank (actualKey terminal) (rowWord (e*a)) (x a)
  let kc (b : ℕ) := binRank (actualKey terminal) (columnWord n (e*b)) (seam b)
  let keyEligible (a : ℕ) := CodeEligible terminal (x a)
  let weights (a b : ℕ) := seamWeight (seam b) (x a) (bit (keyEligible a)*tieWeight (kr a) (kc b))
  let G (a b : ℕ) := bit (C.lower (e*b)≤x a ∧ x a<C.upper (e*b))*weights a b*K a b
  let u (a : ℕ) : ℂ := (headRowSign (e*a):ℂ)
  let v (b : ℕ) : ℂ := ((if headGuard n (e*b) then headColSign n (e*b)/0.896 else 0 :ℝ):ℂ)
  let D := ⌈comparisonAddressSize n⌉₊
  have lift (q : ℕ) (bound : q < addressLimit n) : q < D :=
    bound.trans_le (Nat.ceil_le_ceil (le_max_left _ _))
  have pad : Padding D (comparisonAddressSize n) := ⟨le_max_right _ _,rfl⟩
  have Dpos : 0 < D := Nat.ceil_pos.mpr ((by norm_num : (0:ℝ)<1000000).trans_le pad.large)
  let _ : NeZero D := ⟨Dpos.ne'⟩
  have rowRead (a : ℕ) (ha : a∈R) := head_key_exact theta height large choices ((mem_dividedAxis ep).mp ha)
  have colRead (b : ℕ) (_ : b∈T) : seam b=topKey n terminal (e*b) := head_col_key_exact theta height choices
  have masked : Bounded R T G (headFee e (comparisonCost (comparisonAddressSize n))*S) :=
    head_interval ep choices (fun m hm => (head_row_valid large hm).1)
      (fun c hc => (head_col_valid large (inside hc)).1.1) (fun m hm => by simp [head_short_word hm])
      raw S0 pad x seam (fun b => C.lower (e*b)) (fun b => C.upper (e*b))
      (fun _ => lift _ ((Nat.lt_succ_self _).trans (head_clip_fit height _)))
      (fun _ => lift _ (head_clip_fit height _))
      (fun _ => lift _ (C.lowerFit _)) (fun _ => lift _ (C.upperFit _)) (fun a ha => (rowRead a ha).1.trans (rowRead a ha).2.symm)
      colRead kr kc keyEligible
  have unorm (a : ℕ) (_ : a∈R) : ‖u a‖ ≤ 1 := by simp [u,headRowSign]
  have vnorm (b : ℕ) (hb : b∈T) : ‖v b‖ ≤ 1 := by
    change ‖((if headGuard n (e*b) then headColSign n (e*b)/0.896 else 0 :ℝ):ℂ)‖ ≤ 1
    by_cases guard : headGuard n (e*b)
    · rw [ite_eq_left guard,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤0.896)]
      exact (div_le_one (by norm_num)).mpr (head_col_sign_abs height large (inside ((mem_dividedAxis ep).mp hb)))
    · simp [guard]
  have bound := masked u v unorm vnorm
  have exactPair (a : ℕ) (ha : a∈R) (b : ℕ) (hb : b∈T) :
      headPayoff n A B terminal C (e*a) (e*b) = 0.896*(u a*v b*G a b).re := by
    have rx : x a=actualKey terminal (e*a) := (rowRead a ha).1
    have rh : x a=headKey terminal (e*a) := rx.trans (rowRead a ha).2.symm
    have cs := colRead b hb
    have seamEq : weights a b=headOrderWeight n terminal (e*a) (e*b) := by
      dsimp only [weights,kr,kc,keyEligible,headOrderWeight,guardedTie]
      rw [rh,cs]
    have maskEq : G a b = bit (C.lower (e*b)≤actualKey terminal (e*a) ∧ actualKey terminal (e*a)<C.upper (e*b))*
          (headOrderWeight n terminal (e*a) (e*b)*K a b) := by
      dsimp only [G]
      rw [rx,seamEq]
      ring
    rw [maskEq]
    by_cases guard : headGuard n (e*b)
    · by_cases gate : C.lower (e*b)≤actualKey terminal (e*a) ∧ actualKey terminal (e*a)<C.upper (e*b)
      · simp only [headPayoff,headTests,headTest,guard,gate,bit,true_and,ite_true,one_mul,v,u,
          ←Complex.ofReal_mul,mul_assoc,Complex.re_ofReal_mul,K,Complex.re_mul_ofReal,
          HeadTailCoefficient.signedAxes,headRowSign,headColSign]
        ring
      · simp [headPayoff,headTest,gate,bit]
    · simp [headPayoff,headTest,guard,v]
  have exactSum : headFoldOn n A B terminal k C I e = 0.896*(∑ a∈R,∑ b∈T,u a*v b*G a b).re := by
    unfold headFoldOn
    simp only [Complex.re_sum,mul_sum]
    apply sum_congr rfl
    intro a ha
    apply sum_congr rfl
    exact exactPair a ha
  rw [exactSum,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤0.896)]
  exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans bound) (by norm_num)

#print axioms head_fold_on_bound

end
end OppermannP2.PrimeSingletonMask1077
