import ShiftedLowSplit1230
import ShiftedSingletonCuts1230

/-! An actual singleton row uses one interval under the original
score-key order. This transport is uniform at the lower height. -/
namespace OppermannP2.ShiftedSingletonTensor1230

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
open ShiftedAddresses (addressLimit_eq ordinary_keys_at_846)
open ShiftedActualProjection
open ShiftedLowSplit1230 (headShortCoordinates head_short_word)
open ShiftedExceptional1230 (boundary)
open ShiftedTailTransport (comparisonAddressSize)
open private point_read_at from ShiftedTailTransport
open scoped Classical

noncomputable section

theorem head_row_valid {n m : ℕ} {terminal : ℕ → ℤ} {k : Cell} (large : 3 ≤ cutoff n)
    (hm : m∈headShortCoordinates n boundary terminal k) : rowOK n m ∧ m∈Ico (2^k.2) (2*(2^k.2)) ∧ Odd m := by
  obtain ⟨short,prime⟩ := mem_filter.mp hm
  obtain ⟨x,hx,rfl⟩ := mem_image.mp short
  have read := point_read_at large hx
  have idx := congrArg Prod.snd (mem_filter.mp hx).2
  have box := (Nat.log2_eq_iff prime.ne_zero).mp idx
  exact ⟨read.1,mem_Ico.mpr ⟨box.1,by simpa only [pow_succ,Nat.mul_comm] using box.2⟩,read.2.2.2.1⟩

theorem head_col_valid {n c : ℕ} {terminal : ℕ → ℤ} {k : Cell} (large : 3 ≤ cutoff n)
    (hc : c∈longCoordinatesAt n boundary terminal k) :
    columnOK c ∧ mark n c ∈ allMarks (reference n) ∧ c∈Ico (2^k.1) (2*(2^k.1)) ∧ Odd c := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hc
  have read := point_read_at large hx
  have odd := read.2.2.2.2
  have idx := congrArg Prod.fst (mem_filter.mp hx).2
  have box := (Nat.log2_eq_iff odd.pos.ne').mp idx
  exact ⟨read.2.1,read.2.2.1,mem_Ico.mpr ⟨box.1,by simpa only [pow_succ,Nat.mul_comm] using box.2⟩,odd⟩

structure HeadCuts (n : ℕ) where
  upper : ℕ → ℕ
  lower : ℕ → ℕ
  upperFit : ∀ c, upper c < addressLimit n
  lowerFit : ∀ c, lower c < addressLimit n

def headGuard (n c : ℕ) : Prop :=
  mark n c ∈ allMarks (reference n) ∧
    HeadTailLowCuts.fits (log (mark n c:ℝ)) (0.4444*logReference n) (columnWord n c)

def headTest (n : ℕ) (terminal : ℕ → ℤ) (U L m c : ℕ) : Prop :=
  headGuard n c ∧ L ≤ actualKey terminal m ∧ actualKey terminal m < U

abbrev headTests (n : ℕ) (terminal : ℕ → ℤ) (C : HeadCuts n) (m c : ℕ) : Prop :=
  headTest n terminal (C.upper c) (C.lower c) m c

def headPayoff (n A B : ℕ) (terminal : ℕ → ℤ) (C : HeadCuts n) (m c : ℕ) : ℝ :=
  if headTests n terminal C m c then
    HeadTailCoefficient.signedAxes n m c * (headOrderWeight n terminal m c).re*
      ScoreSieveOddTent.discrepancy (B-A) A (m*c)
  else 0

/-- Extend the actual column cut to total functions with bounded addresses. -/
theorem head_uniform_cuts {n s : ℕ} {terminal : ℕ → ℤ} {k : Cell}
    (theta : LegendreP2.DyadicPrimeMass.Theta4) (height : 846 ≤ logReference n)
    (large : 3 ≤ cutoff n) (choices : ∀ p∈ordinarySet (reference n),∃ w>0,(terminal p,w)∈law p) :
    ∃ C : HeadCuts n, ∀ m∈headShortCoordinates n boundary terminal k, ∀ c∈longCoordinatesAt n boundary terminal k,
      coefficientAt n s boundary terminal (m,c) = if m.Coprime c ∧ headTests n terminal C m c then
        HeadTailCoefficient.signedAxes n m c*(headOrderWeight n terminal m c).re else 0 := by
  have pos : 0<addressLimit n := Nat.ceil_pos.mpr (by unfold addressSize; linarith only [height])
  have pick (c : ℕ) : ∃ U < addressLimit n,∃ L < addressLimit n,
      ∀ m∈headShortCoordinates n boundary terminal k, c∈longCoordinatesAt n boundary terminal k →
        coefficientAt n s boundary terminal (m,c) = if m.Coprime c ∧ headTest n terminal U L m c then
          HeadTailCoefficient.signedAxes n m c*(headOrderWeight n terminal m c).re else 0 := by
    by_cases hc : c∈longCoordinatesAt n boundary terminal k
    · have cv := (head_col_valid large hc).1
      have low := long_is_low_at large hc
      obtain ⟨U,UF,L,LF,read⟩ := ShiftedSingletonCuts1230.head_column_interval (s:=s) theta height large choices cv low
      refine ⟨U,UF,L,LF,fun m hm _ => ?_⟩
      rw [coefficient_of_low_column_at large low]
      simpa only [headTest,headGuard,and_assoc] using read m m (head_row_valid large hm).1 (head_short_word hm)
    · exact ⟨0,pos,0,pos,fun _ _ h => (hc h).elim⟩
  choose U UF L LF facts using pick
  exact ⟨⟨U,L,UF,LF⟩,fun m hm c hc => facts c m hm hc⟩

private def headClip (n q : ℕ) : ℕ := min (addressLimit n-2) q

private theorem head_clip_fit {n : ℕ} (height : 846 ≤ logReference n) (q : ℕ) :
    headClip n q+1 < addressLimit n := by
  have D := addressLimit_eq (n:=n) (le_trans (by norm_num) height)
  have bound := min_le_left (addressLimit n-2) q
  unfold headClip
  omega

private theorem head_clip_eq {n q : ℕ} (height : 846 ≤ logReference n) (small : q < keyLimit n) :
    headClip n q=q := by
  unfold headClip
  rw [addressLimit_eq (le_trans (by norm_num) height)]
  exact min_eq_right (by omega)

private def headRowSign (m : ℕ) : ℝ := (-1:ℝ)^m.primeFactors.card
private def headColSign (n c : ℕ) : ℝ :=
  markCoefficient (reference n) (mark n c)*(-1:ℝ)^(c.primeFactors∩ordinarySet (reference n)).card

private theorem head_col_sign_abs {n c : ℕ} {terminal : ℕ → ℤ} {k : Cell}
    (height : 846 ≤ logReference n) (large : 3 ≤ cutoff n) (hc : c∈longCoordinatesAt n boundary terminal k) :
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
    (theta : LegendreP2.DyadicPrimeMass.Theta4) (height : 846 ≤ logReference n) (large : 3 ≤ cutoff n)
    (choices : ∀ p∈ordinarySet (reference n),∃ w>0,(terminal p,w)∈law p)
    (hm : m∈headShortCoordinates n boundary terminal k) :
    headClip n (actualKey terminal m)=actualKey terminal m ∧ headKey terminal m=actualKey terminal m := by
  have word := head_short_word hm
  have ordinary := row_word_prime (head_row_valid large hm).1 (show m∈rowWord m by simp [word])
  refine ⟨head_clip_eq height (ordinary_keys_at_846 theta height choices m ordinary),?_⟩
  rw [headKey,word]
  rfl

private theorem head_col_key_exact {n c : ℕ} {terminal : ℕ → ℤ}
    (theta : LegendreP2.DyadicPrimeMass.Theta4) (height : 846 ≤ logReference n)
    (choices : ∀ p∈ordinarySet (reference n),∃ w>0,(terminal p,w)∈law p) :
    headClip n (topKey n terminal c)=topKey n terminal c := by
  have kp : 0 < keyLimit n := Nat.ceil_pos.mpr (by linarith only [height])
  exact head_clip_eq height (HeadTailLowCuts.seam_addresses (mid:=columnWord n c) kp
    (fun p hp => ordinary_keys_at_846 theta height choices p (mem_col_word.mp hp).2)).1

def headFold (n A B : ℕ) (terminal : ℕ → ℤ) (k : Cell) (C : HeadCuts n) (e : ℕ) : ℝ :=
  ∑ a∈dividedAxis (headShortCoordinates n boundary terminal k) e,
    ∑ b∈dividedAxis (longCoordinatesAt n boundary terminal k) e, headPayoff n A B terminal C (e*a) (e*b)

/-- Rank parity affects only the column endpoints. The marked coefficient
is therefore bounded by `0.896` on one common axis. -/
theorem head_fold_bound {n A B e : ℕ} {terminal : ℕ → ℤ} {k : Cell}
    (theta : LegendreP2.DyadicPrimeMass.Theta4) (height : 846 ≤ logReference n)
    (large : 3 ≤ cutoff n) (ep : 0 < e) (choices : ∀ p∈ordinarySet (reference n),∃ w>0,(terminal p,w)∈law p)
    (C : HeadCuts n) {S : ℝ} (S0 : 0 ≤ S)
    (raw : Bounded (dividedAxis (headShortCoordinates n boundary terminal k) e)
      (dividedAxis (longCoordinatesAt n boundary terminal k) e)
      (fun a b => (ScoreSieveOddTent.discrepancy (B-A) A ((e*a)*(e*b)):ℂ)) S) :
    |headFold n A B terminal k C e| ≤ 0.896*(headFee e (comparisonCost (comparisonAddressSize n))*S) := by
  let R := dividedAxis (headShortCoordinates n boundary terminal k) e
  let T := dividedAxis (longCoordinatesAt n boundary terminal k) e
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
      (fun c hc => (head_col_valid large hc).1.1) (fun m hm => by simp [head_short_word hm])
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
      exact (div_le_one (by norm_num)).mpr (head_col_sign_abs height large ((mem_dividedAxis ep).mp hb))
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
  have exactSum : headFold n A B terminal k C e = 0.896*(∑ a∈R,∑ b∈T,u a*v b*G a b).re := by
    unfold headFold
    simp only [Complex.re_sum,mul_sum]
    apply sum_congr rfl
    intro a ha
    apply sum_congr rfl
    exact exactPair a ha
  rw [exactSum,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤0.896)]
  exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans bound) (by norm_num)

#print axioms head_uniform_cuts
#print axioms head_fold_bound

end
end OppermannP2.ShiftedSingletonTensor1230
