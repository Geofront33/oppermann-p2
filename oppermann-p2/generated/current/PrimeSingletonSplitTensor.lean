import D9SplitFold
import PrimeSingletonFourier
import PrimeSingletonSplitMask
import ShiftedSingletonRay1230

/-! The low marked singleton uses the old comparison masks on a column
subset, with the prime collision bound on its short coordinate. -/

namespace OppermannP2.PrimeSingletonSplitTensor

open Finset Real LegendreP2.Comparison
open LegendreP2.FullScore (Cell)
open LegendreP2.DyadicPrimeMass (Theta4)
open TentTailCount (reference logReference cutoff)
open TailHeight (height2 height2_log)
open EulerScoreLaw (law)
open ScoreSievePhysicalAxes (ordinarySet)
open ScoreSieveCoprime (dividedAxis)
open ScoreSieveWordMasks (comparisonCost)
open HeadTailBoxKernel (headFee divided_axis_identity)
open ShiftedTailTransport (comparisonAddressSize)
open ShiftedActualProjection (longCoordinatesAt coefficientAt)
open ShiftedLowSplit1230 (headShortCoordinates)
open ShiftedSingletonTensor1230 (HeadCuts)
open PrimeSingletonSplitCuts (headPayoff head_row_valid head_col_valid headTests head_uniform_cuts)
open HeadTailFoldWheel (headOrderWeight)
open D9Ray1077Assembly (lowColumns)
open D9SplitFold (headLow)
open PrimeSingletonSplitMask (headFoldOn head_fold_on_bound head_col_sign_abs)
open ShiftedIdentityTensor (boxPrice diagonalPrice positivePrice)
open ScoreSieveFrequencyBoxExperiment (positive)
open PrefixCrossedMomentsAudit (dyad)
open private dyad_pos cast_axis from OppermannP2.Analytic.HeadTail.PrefixCrossedMomentsAudit
open private tensor_from_rectangle from ShiftedIdentityTensor
open private headRowSign headColSign from PrimeSingletonMask1077
open private head_weight_le multiple_count from ShiftedSingletonRay
open scoped Classical

noncomputable section

def primeDiagonal (M N : ℕ) (r : ℝ) : ℝ :=
  (6.27/8)*0.282*sqrt (M/r)*min 1 (((11/5:ℝ)*((M:ℝ)*N/r))^(3/2:ℝ))

def selectedDiagonalAt (cut : ℝ) (r : ℝ) (k : Cell) : ℝ :=
  if cut ≤ (k.2:ℝ) then primeDiagonal (2^k.1) (2^k.2) r
  else diagonalPrice (2^k.1) (2^k.2) r

def priceAt (cut : ℝ) (n : ℕ) (r : ℝ) (k : Cell) : ℝ :=
  r*(selectedDiagonalAt cut r k+positivePrice (2^k.1) (2^k.2) (reference n) r 1+
    ImprovedIdentityInverse.normalizedPrice (2^k.1) (2^k.2) (reference n) r 1)

private theorem diagonal_scale {P N : ℕ} {r : ℝ} (pp : 0 < P) (np : 0 < N) (rp : 0 < r) :
    WeightedOddBlock.diagonalBase P N (1/(4*((2*P:ℕ):ℝ)))*(((2*P:ℕ):ℝ)*N/r)^(1/2:ℝ) =
      sqrt (((2*P:ℕ):ℝ)/r)/(4*sqrt 2) := by
  have pR : (0:ℝ)<P := by exact_mod_cast pp
  have nR : (0:ℝ)<N := by exact_mod_cast np
  rw [←sqrt_eq_rpow]
  unfold WeightedOddBlock.diagonalBase
  rw [←sqrt_mul (by positivity)]
  have scale : (1/(4*((2*P:ℕ):ℝ))*P/(4*(N:ℝ)))*(((2*P:ℕ):ℝ)*N/r) =
      (((2*P:ℕ):ℝ)/r)/32 := by
    push_cast
    field_simp
    ring
  rw [scale,sqrt_div (by positivity),show sqrt (32:ℝ)=4*sqrt 2 by
    rw [show (32:ℝ)=16*2 by norm_num,sqrt_mul (by norm_num : (0:ℝ)≤16)]
    norm_num]

private theorem tensor_prime {n A B P N : ℕ}
    (hn : 2 ≤ n) (ha : n^2 ≤ A) (hab : A ≤ B) (hb : B ≤ n^2+2*n) (wide : 2 ≤ B-A)
    (height : 8 ≤ logReference n) (pp : 0 < P) (np : 0 < N)
    (I J : Finset ℕ) (longBox : I ⊆ Ico (2*P) (2*(2*P))) (shortBox : J ⊆ Ico N (2*N))
    (longOdd : ∀ m ∈ I, Odd m) (shortOdd : ∀ d ∈ J, Odd d)
    (degree : log ((2*P:ℕ):ℝ)+log (N:ℝ) ≤ (11/20:ℝ)*logReference n)
    (recip : (∑ m ∈ I,1/(m:ℝ)^2) ≤ 1/(4*((2*P:ℕ):ℝ)))
    (density : (J.card:ℝ) ≤ N) (prime : ∀ d∈J,d.Prime) (thin : (J.card:ℝ) ≤ 0.0368*N) :
    let r : ℝ := halfRadius (B-A)
    Bounded (dividedAxis J 1) (dividedAxis I 1)
      (fun d m => (ScoreSieveOddTent.discrepancy (B-A) A (d*m):ℂ))
      (r*(primeDiagonal (2*P) N r+positivePrice (2*P) N (reference n) r 1+
        ImprovedIdentityInverse.normalizedPrice (2*P) N (reference n) r 1)) := by
  intro r
  apply tensor_from_rectangle hn ha hab hb height (by omega) np I J longBox shortBox longOdd shortOdd degree
  intro a b stop au bu fits lo up
  have long : I ⊆ Ico (2*P) (4*P) := by
    simpa only [←mul_assoc,show (2:ℕ)*2=4 by decide] using longBox
  have raw := PrimeSingletonFourier.rectangle_price (fold:=1) (X:=reference n/2) (rho:=1) wide (by decide) pp np
    (by positivity) I J a b stop long longOdd
    (fun d hd => ⟨(mem_Ico.mp (shortBox hd)).1,(mem_Ico.mp (shortBox hd)).2,shortOdd d hd⟩)
    recip (by simpa only [one_mul] using density) (by norm_num) prime (by norm_num) thin au bu
    (by simpa only [one_mul] using fits)
    (by simpa only [mul_one,Nat.cast_ofNat,Nat.cast_one] using lo)
    (by simpa only [mul_one,Nat.cast_ofNat,Nat.cast_one] using up)
  dsimp only at raw
  have radius : 2*((halfRadius (B-A):ℝ)/2)=r := by unfold r; ring
  simp only [mul_one,Nat.cast_ofNat,radius] at raw
  have rp : 0 < r := by
    unfold r
    exact_mod_cast (show 0 < halfRadius (B-A) by unfold halfRadius; omega)
  let Q := (((2*P:ℕ):ℝ)*N/r)
  let clip := min 1 (((11/5:ℝ)*Q)^(3/2:ℝ))
  have cl0 : 0 ≤ clip := by unfold clip Q; positivity
  have dcap : sqrt (4*(0.0368:ℝ)+8*(0.0368:ℝ)^2) ≤ 0.282*sqrt 2 := by
    apply sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [mul_pow,sq_sqrt (by norm_num : (0:ℝ)≤2)]
    norm_num
  have scale := diagonal_scale pp np rp
  have main : WeightedOddBlock.diagonalBase P N (1/(4*((2*P:ℕ):ℝ)))*
      sqrt (4*(0.0368:ℝ)+8*(0.0368:ℝ)^2)*Q^(1/2:ℝ) ≤
      0.282*sqrt (((2*P:ℕ):ℝ)/r)/4 := by
    calc
      _ = (WeightedOddBlock.diagonalBase P N (1/(4*((2*P:ℕ):ℝ)))*Q^(1/2:ℝ))*
          sqrt (4*(0.0368:ℝ)+8*(0.0368:ℝ)^2) := by ring
      _ ≤ (sqrt (((2*P:ℕ):ℝ)/r)/(4*sqrt 2))*(0.282*sqrt 2) := by
        rw [show WeightedOddBlock.diagonalBase P N (1/(4*((2*P:ℕ):ℝ)))*Q^(1/2:ℝ)=_ from scale]
        exact mul_le_mul_of_nonneg_left dcap (by positivity)
      _ = _ := by field_simp [ne_of_gt (sqrt_pos.2 (by norm_num : (0:ℝ)<2))]
  refine raw.trans ?_
  unfold primeDiagonal positivePrice ImprovedIdentityInverse.normalizedPrice
  have part := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left main (by norm_num : (0:ℝ)≤6.27)) cl0) (by positivity : 0 ≤ r/2)
  unfold Q clip at part
  change (r/2)*(6.27*(WeightedOddBlock.diagonalBase P N (1/(4*((2*P:ℕ):ℝ)))*
    sqrt (4*(0.0368:ℝ)+8*(0.0368:ℝ)^2))*(((2*P:ℕ):ℝ)*N/r)^(1/2:ℝ)*
    min 1 (((11/5:ℝ)*(((2*P:ℕ):ℝ)*N/r))^(3/2:ℝ)) + _ + _ + _) ≤ _
  linarith only [part]


private theorem payoff_le_one {n A B m c : ℕ} {split : ℝ} {terminal : ℕ → ℤ} {k : Cell}
    (height : 124 ≤ logReference n) (large : 3 ≤ cutoff n) (wide : 2 ≤ B-A)
    (hm : m∈headShortCoordinates n split terminal k) (hc : c∈longCoordinatesAt n split terminal k)
    (fit : m*c≤A) (C : HeadCuts n) :
    |headPayoff n A B split terminal C m c| ≤ 1 := by
  by_cases accept : headTests n split terminal C m c
  · have mo := (head_row_valid large hm).2.2
    have co := (head_col_valid large hc).2.2.2
    have disc := (ScoreSieveOddTent.abs_discrepancy_le wide (mo.mul co) (Nat.mul_pos mo.pos co.pos) fit).trans
      (min_le_left _ _)
    have weight := (Complex.abs_re_le_norm (headOrderWeight n terminal m c)).trans (head_weight_le n terminal m c)
    have axe : |HeadTailCoefficient.signedAxes n m c| ≤ 1 := by
      change |headRowSign m * headColSign n c| ≤ 1
      rw [abs_mul,show |headRowSign m|=1 by simp [headRowSign],one_mul]
      exact (head_col_sign_abs height large hc).trans (by norm_num)
    rw [headPayoff,ite_eq_left accept,abs_mul,abs_mul]
    exact (mul_le_mul ((mul_le_mul axe weight (abs_nonneg _) zero_le_one).trans_eq (by ring))
      disc (abs_nonneg _) zero_le_one).trans_eq (by ring)
  · simp [headPayoff,accept]

theorem head_price_point_of_log {n A B s : ℕ} {split : ℝ} {terminal : ℕ → ℤ} {k : Cell}
    {cut : ℝ} (cutFloor : 39 < cut)
    (theta : Theta4) (hn : 2 ≤ n) (ha : n^2 ≤ A) (hab : A ≤ B) (hb : B ≤ n^2+2*n)
    (L124 : 124 ≤ logReference n) (wide : 2 ≤ B-A) (large : 3 ≤ cutoff n) (bhi : split ≤ 0.467)
    (choices : ∀ p∈ordinarySet (reference n),∃ w>0,(terminal p,w)∈law p)
    (hit : k∈OccupiedSupport.boxesAt n 0 split terminal) (long : 0<k.1) :
    |headLow n A B s split terminal k| ≤
      (0.896*(2*comparisonCost (comparisonAddressSize n)+1))*
        priceAt cut n (halfRadius (B-A):ℝ) k +
        2*dyad k.1 := by
  let M : ℕ := 2^k.1
  let N : ℕ := 2^k.2
  let R := headShortCoordinates n split terminal k
  let T := lowColumns n (longCoordinatesAt n split terminal k)
  have inside : T ⊆ longCoordinatesAt n split terminal k := filter_subset _ _
  let r : ℝ := halfRadius (B-A)
  have xp : 0 < reference n := by positivity
  have mp : 0 < M := by unfold M; positivity
  have np : 0 < N := by unfold N; positivity
  have rowRead (m : ℕ) (hm : m∈R) := head_row_valid large hm
  have colRead (c : ℕ) (hc : c∈T) := head_col_valid large (inside hc)
  have longBox : T ⊆ Ico M (2*M) := fun c hc => (colRead c hc).2.2.1
  have shortBox : R ⊆ Ico N (2*N) := fun m hm => (rowRead m hm).2.1
  have deg : log (M:ℝ)+log (N:ℝ) ≤ (11/20:ℝ)*logReference n := by
    have geom := (OccupiedBoxGeometry.box_bounds_at (by linarith only [L124] : 1 ≤ logReference n)
      bhi choices hit).2.2
    unfold M N
    push_cast
    rw [log_pow,log_pow,←add_mul]
    have scaled := mul_le_mul_of_nonneg_right geom (log_nonneg (by norm_num : (1:ℝ)≤2))
    rw [mul_assoc,height2_log] at scaled
    norm_num at scaled ⊢
    exact scaled
  have center : reference n/2 ≤ A := by
    obtain ⟨base,_⟩ := PrefixRectangle.actual_window_scale (fold:=1) hn ha hab hb (by decide)
    apply (div_le_div_iff_of_pos_right (by norm_num : (0:ℝ)<2)).mp
    simpa only [mul_one,Nat.cast_ofNat] using base
  have fitArea := ShiftedIdentityTensor.moduli_below_center xp (by linarith only [L124]) mp np deg center
  have fits (m : ℕ) (hm : m∈R) (c : ℕ) (hc : c∈T) : m*c≤A := by
    obtain ⟨_,mu⟩ := mem_Ico.mp (shortBox hm)
    obtain ⟨_,cu⟩ := mem_Ico.mp (longBox hc)
    exact (Nat.mul_le_mul mu.le cu.le).trans (by
      rw [show (2*N)*(2*M)=4*M*N by ring]
      exact fitArea)
  obtain ⟨j,jEq⟩ := Nat.exists_eq_succ_of_ne_zero long.ne'
  have even : Even M := by
    refine ⟨2^j,?_⟩
    unfold M
    rw [jEq,pow_succ]
    omega
  have recip := ScoreSieveOddReciprocalMomentExperiment.odd_square_reciprocal_sum T mp even
    (fun c hc => ⟨(mem_Ico.mp (longBox hc)).1,(mem_Ico.mp (longBox hc)).2,(colRead c hc).2.2.2⟩)
  have density : (R.card:ℝ) ≤ N := by
    have size := card_le_card shortBox
    rw [Nat.card_Ico,show 2*N-N=N by omega] at size
    exact_mod_cast size
  have raw : Bounded (dividedAxis R 1) (dividedAxis T 1)
      (fun m c => (ScoreSieveOddTent.discrepancy (B-A) A (m*c):ℂ)) (priceAt cut n r k) := by
    by_cases deep : cut ≤ (k.2:ℝ)
    · unfold priceAt selectedDiagonalAt
      rw [ite_eq_left deep]
      have Mread : M=2*2^j := by unfold M; rw [jEq,pow_succ,Nat.mul_comm]
      have primes (m : ℕ) (hm : m∈R) : m.Prime := (mem_filter.mp hm).2
      have rowNat : 40 ≤ k.2 := by
        have j : (39:ℝ) < k.2 := cutFloor.trans_le deep
        exact Nat.succ_le_of_lt (by exact_mod_cast j)
      have logN : (27.7258:ℝ) ≤ log (N:ℝ) := by
        unfold N
        push_cast
        rw [log_pow]
        have jcast : (40:ℝ) ≤ k.2 := by exact_mod_cast rowNat
        have product := mul_le_mul_of_nonneg_right jcast (log_nonneg (by norm_num : (1:ℝ)≤2))
        linarith only [product,Real.log_two_gt_d9]
      have count := ScoreSieveCofactorPrimeCount.dyadic_prime_count theta (Nat.cast_pos.mpr np)
        (show 14 ≤ log (N:ℝ) by linarith only [logN]) R (fun m hm =>
          ⟨primes m hm,by exact_mod_cast (mem_Ico.mp (shortBox hm)).1,
            by exact_mod_cast (mem_Ico.mp (shortBox hm)).2.le⟩)
      have thin : (R.card:ℝ) ≤ 0.0368*(N:ℝ) := by
        apply count.trans
        apply (div_le_iff₀ (show 0 < log (N:ℝ) by linarith only [logN])).mpr
        nlinarith only [mul_le_mul_of_nonneg_left logN (Nat.cast_nonneg N)]
      have bound := tensor_prime (P:=2^j) hn ha hab hb wide (by linarith only [L124])
        (by positivity) np T R (by rw [←Mread]; exact longBox) shortBox
        (fun c hc => (colRead c hc).2.2.2) (fun m hm => (rowRead m hm).2.2)
        (by rw [←Mread]; exact deg) (by rw [←Mread]; exact recip) density primes thin
      rw [←Mread] at bound
      exact bound
    · unfold priceAt selectedDiagonalAt
      rw [ite_eq_right deep]
      exact ShiftedIdentityTensor.tensor hn ha hab hb wide (by linarith only [L124]) mp np T R longBox shortBox
        (fun c hc => (colRead c hc).2.2.2) (fun m hm => (rowRead m hm).2.2) deg recip
        (by simpa only [one_mul] using density) (by norm_num)
  obtain ⟨C,read⟩ := head_uniform_cuts (s:=s) (k:=k) (split:=split) theta L124 bhi large choices
  have raw' : Bounded (dividedAxis R 1) (dividedAxis T 1)
      (fun m c => (ScoreSieveOddTent.discrepancy (B-A) A ((1*m)*(1*c)):ℂ)) (priceAt cut n r k) := by
    simpa only [one_mul] using raw
  have rPositive : 0 < r := by
    unfold r
    exact_mod_cast (show 0 < halfRadius (B-A) by unfold halfRadius; omega)
  have normP : 0 ≤ priceAt cut n r k := by
    unfold priceAt selectedDiagonalAt
    split_ifs
    · unfold primeDiagonal positivePrice positive
      rw [ImprovedIdentityInverse.normalized_price_eq M N mp np xp rPositive]
      positivity
    · exact ShiftedIdentityTensor.boxPrice_nonneg M N mp np xp rPositive (by norm_num)
  have full := head_fold_on_bound theta L124 large Nat.one_pos choices C T inside normP raw'
  unfold headFoldOn at full
  rw [divided_axis_identity,divided_axis_identity] at full
  simp only [one_mul,headFee,ite_true] at full
  let correction := ∑ m∈R,∑ c∈T.filter (fun c => ¬m.Coprime c),headPayoff n A B split terminal C m c
  have decomposition : headLow n A B s split terminal k + correction =
      ∑ m∈R,∑ c∈T,headPayoff n A B split terminal C m c := by
    unfold headLow correction
    simp only [R,T, sum_filter,←sum_add_distrib]
    apply sum_congr rfl
    intro m hm
    apply sum_congr rfl
    intro c hc
    rw [read m hm c (inside hc)]
    by_cases cop : m.Coprime c
    · by_cases gate : headTests n split terminal C m c <;> simp [cop,gate,headPayoff]
    · simp [cop]
  have correctionCap : |correction| ≤ 2*dyad k.1 := by
    have mBound (m : ℕ) (hm : m∈R) :
        |∑ c∈T.filter (fun c => ¬ m.Coprime c),headPayoff n A B split terminal C m c| ≤ 2*(M:ℝ)/N := by
      have prime := (mem_filter.mp hm).2
      calc
        _ ≤ ∑ c∈T.filter (fun c => ¬ m.Coprime c), |headPayoff n A B split terminal C m c| :=
          abs_sum_le_sum_abs _ _
        _ ≤ ∑ _c∈T.filter (fun c => ¬ m.Coprime c), (1:ℝ) :=
          sum_le_sum fun c hc =>
            payoff_le_one L124 large wide hm (inside (mem_filter.mp hc).1) (fits m hm c (mem_filter.mp hc).1) C
        _ = ((T.filter (fun c => m ∣ c)).card:ℝ) := by simp [prime.coprime_iff_not_dvd]
        _ ≤ (2*(M:ℝ))/m := multiple_count prime.pos longBox mp
        _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr np)
          (by exact_mod_cast (mem_Ico.mp (shortBox hm)).1)
    have card : (R.card:ℝ) ≤ N := by
      have k := card_le_card shortBox
      rw [Nat.card_Ico,show 2*N-N=N by omega] at k
      exact_mod_cast k
    calc
      _ ≤ ∑ m∈R,|∑ c∈T.filter (fun c => ¬ m.Coprime c),headPayoff n A B split terminal C m c| :=
        abs_sum_le_sum_abs _ _
      _ ≤ (R.card:ℝ)*(2*(M:ℝ)/N) := (sum_le_sum mBound).trans_eq (by simp)
      _ ≤ (N:ℝ)*(2*(M:ℝ)/N) := mul_le_mul_of_nonneg_right card (by positivity)
      _ = _ := by rw [← cast_axis]; field_simp; rfl
  have subtract : headLow n A B s split terminal k =
      (∑ m∈R,∑ c∈T,headPayoff n A B split terminal C m c)-correction :=
    eq_sub_of_add_eq decomposition
  rw [subtract]
  exact (abs_sub _ _).trans (add_le_add (by simpa only [mul_assoc] using full) correctionCap)


theorem head_price_point_at {n A B s : ℕ} {split : ℝ} {terminal : ℕ → ℤ} {k : Cell}
    {cut : ℝ} (cutFloor : 39 < cut)
    (theta : Theta4) (hn : 2 ≤ n) (ha : n^2 ≤ A) (hab : A ≤ B) (hb : B ≤ n^2+2*n)
    (height : 1000 ≤ height2 n) (wide : 2 ≤ B-A) (large : 3 ≤ cutoff n) (bhi : split ≤ 0.467)
    (choices : ∀ p∈ordinarySet (reference n),∃ w>0,(terminal p,w)∈law p)
    (hit : k∈OccupiedSupport.boxesAt n 0 split terminal) (long : 0<k.1) :
    |headLow n A B s split terminal k| ≤
      (0.896*(2*comparisonCost (comparisonAddressSize n)+1))*
        priceAt cut n (halfRadius (B-A):ℝ) k + 2*dyad k.1 := by
  have lower := mul_le_mul_of_nonneg_right height (log_nonneg (by norm_num : (1:ℝ)≤2))
  rw [height2_log] at lower
  exact head_price_point_of_log cutFloor theta hn ha hab hb
    (by linarith only [lower,Real.log_two_gt_d9]) wide large bhi choices hit long

#print axioms head_price_point_of_log
#print axioms head_price_point_at

end
end OppermannP2.PrimeSingletonSplitTensor
