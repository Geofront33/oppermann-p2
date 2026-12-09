import ShiftedSingletonTensor
import Batteries.Tactic.OpenPrivate

/-! The singleton row reuses the common identity-box estimate. Dropping
coprimality costs only pairs in which the long modulus is a multiple of
the single short prime. -/
namespace OppermannP2.ShiftedSingletonRay

open Finset Real
open TentTailCount hiding comparisonCost
open LegendreP2.FullScore (Cell)
open LegendreP2.DyadicPrimeMass (Theta4)
open ScoreSievePhysicalAxes (ordinarySet)
open ScoreSieveCoprime (dividedAxis)
open ScoreSieveShiftedMass (triangularMean shiftWidth)
open ScoreSieveWordMasks (comparisonCost guardedTie seamWeight_eq tieWeight)
open TailHeight (height2 height2_log)
open HeadTailAddresses (addressSize)
open HeadTailFoldWheel (headOrderWeight)
open HeadTailBoxKernel (headFee divided_axis_identity)
open EulerScoreLaw (law)
open ShiftedActualProjection (longCoordinates shortCoordinates coefficient)
open ShiftedLowSplit (headShortCoordinates headContribution)
open ShiftedSingletonTensor (HeadCuts headPayoff headTests headFold head_col_valid head_row_valid head_uniform_cuts head_fold_bound)
open ShiftedIdentityTensor (boxPrice)
open PrefixCrossedMomentsAudit (dyad)
open private head_col_sign_abs headRowSign headColSign from ShiftedSingletonTensor
open private box_degree from ShiftedIdentityGroup
open private abs_mean_le from ShiftedIdentityRay
open private dyad_pos dyad_order cast_axis from OppermannP2.Analytic.HeadTail.PrefixCrossedMomentsAudit
open scoped Classical

noncomputable section

def density (n : ℕ) (terminal : ℕ → ℤ) (k : Cell) : ℝ :=
  ((headShortCoordinates n terminal k).card:ℝ)/dyad k.2

private theorem head_weight_le (n : ℕ) (terminal : ℕ → ℤ) (m c : ℕ) :
    ‖headOrderWeight n terminal m c‖ ≤ 1 := by
  unfold headOrderWeight
  rw [seamWeight_eq]
  split_ifs <;> try simp
  unfold guardedTie ScoreSieveWordMasks.bit
  split_ifs <;> try simp
  unfold tieWeight
  rw [Complex.norm_real, Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  apply inv_le_one_of_one_le₀
  exact_mod_cast Nat.choose_pos (Nat.le_add_right _ _)

private theorem payoff_le_one {n A B m c : ℕ} {terminal : ℕ → ℤ} {k : Cell}
    (height : 968 ≤ logReference n) (large : 3 ≤ cutoff n) (wide : 2 ≤ B-A)
    (hm : m∈headShortCoordinates n terminal k) (hc : c∈longCoordinates n terminal k)
    (fit : m*c≤A) (C : HeadCuts n) :
    |headPayoff n A B terminal C m c| ≤ 1 := by
  by_cases accept : headTests n terminal C m c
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

private theorem multiple_count {m M : ℕ} (mp : 0 < m) {T : Finset ℕ} (sub : T ⊆ Ico M (2*M))
    (Mp : 0 < M) : ((T.filter (fun c => m∣c)).card:ℝ) ≤ (2*(M:ℝ))/m := by
  have child : T.filter (fun c => m∣c) ⊆ (Ioc 0 (2*M)).filter (fun c => m∣c) := by
    intro c h
    obtain ⟨inT,divisor⟩ := mem_filter.mp h
    have rest := mem_Ico.mp (sub inT)
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Mp.trans_le rest.1,rest.2.le⟩,divisor⟩
  have card := card_le_card child
  rw [Nat.Ioc_filter_dvd_card_eq_div] at card
  have floor : (((2*M)/m:ℕ):ℝ) ≤ (2*(M:ℝ))/m := by
    apply (le_div_iff₀ (Nat.cast_pos.mpr mp)).mpr
    exact_mod_cast Nat.div_mul_le_self (2*M) m
  exact (by exact_mod_cast card : ((T.filter (fun c => m∣c)).card:ℝ) ≤ (((2*M)/m:ℕ):ℝ)).trans floor

/-- The exact singleton rectangle with the divisibility mask removed
differs by at most twice the long dyadic scale. This direct count
does not use a Fourier estimate on the nonidentity quotient. -/
theorem head_price_point {n A B s : ℕ} {terminal : ℕ → ℤ} {k : Cell}
    (theta : Theta4) (hn : 2 ≤ n) (ha : n^2 ≤ A) (hab : A ≤ B) (hb : B ≤ n^2+2*n)
    (height : 968 ≤ logReference n) (wide : 2 ≤ B-A) (large : 3 ≤ cutoff n)
    (choices : ∀ p∈ordinarySet (reference n),∃ w>0,(terminal p,w)∈law p)
    (hit : k∈OccupiedSupport.boxes n 0 terminal) (long : 0<k.1) :
    |headContribution n A B s terminal k| ≤
      (0.896*(2*comparisonCost (addressSize n)+1))*
        boxPrice (2^k.1) (2^k.2) (reference n) (halfRadius (B-A):ℝ) (density n terminal k) +
        2*dyad k.1 := by
  let M : ℕ := 2^k.1
  let N : ℕ := 2^k.2
  let R := headShortCoordinates n terminal k
  let T := longCoordinates n terminal k
  let r : ℝ := halfRadius (B-A)
  let rho := density n terminal k
  have xp : 0 < reference n := by positivity
  have mp : 0 < M := by unfold M; positivity
  have np : 0 < N := by unfold N; positivity
  have rowRead (m : ℕ) (hm : m∈R) := head_row_valid large hm
  have colRead (c : ℕ) (hc : c∈T) := head_col_valid large hc
  have longBox : T ⊆ Ico M (2*M) := fun c hc => (colRead c hc).2.2.1
  have shortBox : R ⊆ Ico N (2*N) := fun m hm => (rowRead m hm).2.1
  have deg := box_degree (by linarith only [height]) choices hit
  have center : reference n/2 ≤ A := by
    obtain ⟨base,_⟩ := PrefixRectangle.actual_window_scale (fold:=1) hn ha hab hb (by decide)
    apply (div_le_div_iff_of_pos_right (by norm_num : (0:ℝ)<2)).mp
    simpa only [mul_one,Nat.cast_ofNat] using base
  have fitArea := ShiftedIdentityTensor.moduli_below_center xp (by linarith only [height]) mp np deg center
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
  have rho0 : 0 ≤ rho := div_nonneg (Nat.cast_nonneg _) (dyad_pos _).le
  have rhoFit : (R.card:ℝ) ≤ rho*N := by
    change (R.card:ℝ) ≤ (R.card:ℝ)/dyad k.2 * (N:ℝ)
    rw [show (N:ℝ)=dyad k.2 from cast_axis _, div_mul_cancel₀ _ (dyad_pos _).ne']
  have raw := ShiftedIdentityTensor.tensor hn ha hab hb wide (by linarith only [height]) mp np T R longBox shortBox
    (fun c hc => (colRead c hc).2.2.2) (fun m hm => (rowRead m hm).2.2) deg recip rhoFit rho0
  obtain ⟨C,read⟩ := head_uniform_cuts (s:=s) (k:=k) theta height large choices
  have raw' : LegendreP2.Comparison.Bounded (dividedAxis R 1) (dividedAxis T 1)
      (fun m c => (ScoreSieveOddTent.discrepancy (B-A) A ((1*m)*(1*c)):ℂ))
      (boxPrice M N (reference n) r rho) := by simpa only [one_mul] using raw
  have rPositive : 0 < r := by
    unfold r
    exact_mod_cast (show 0 < halfRadius (B-A) by unfold halfRadius; omega)
  have normP := ShiftedIdentityTensor.boxPrice_nonneg M N mp np xp rPositive rho0
  have full := head_fold_bound theta height large Nat.one_pos choices C normP raw'
  unfold headFold at full
  rw [divided_axis_identity,divided_axis_identity] at full
  simp only [one_mul,headFee,ite_true] at full
  let correction := ∑ m∈R,∑ c∈T.filter (fun c => ¬m.Coprime c),headPayoff n A B terminal C m c
  have split : headContribution n A B s terminal k + correction =
      ∑ m∈R,∑ c∈T,headPayoff n A B terminal C m c := by
    unfold headContribution correction
    simp only [R,T, sum_filter,←sum_add_distrib]
    apply sum_congr rfl
    intro m hm
    apply sum_congr rfl
    intro c hc
    rw [read m hm c hc]
    by_cases cop : m.Coprime c
    · by_cases gate : headTests n terminal C m c <;> simp [cop,gate,headPayoff]
    · simp [cop]
  have correctionCap : |correction| ≤ 2*dyad k.1 := by
    have mBound (m : ℕ) (hm : m∈R) :
        |∑ c∈T.filter (fun c => ¬ m.Coprime c),headPayoff n A B terminal C m c| ≤ 2*(M:ℝ)/N := by
      have prime := (mem_filter.mp hm).2
      calc
        _ ≤ ∑ c∈T.filter (fun c => ¬ m.Coprime c), |headPayoff n A B terminal C m c| :=
          abs_sum_le_sum_abs _ _
        _ ≤ ∑ _c∈T.filter (fun c => ¬ m.Coprime c), (1:ℝ) :=
          sum_le_sum fun c hc =>
            payoff_le_one height large wide hm (mem_filter.mp hc).1 (fits m hm c (mem_filter.mp hc).1) C
        _ = ((T.filter (fun c => m ∣ c)).card:ℝ) := by simp [prime.coprime_iff_not_dvd]
        _ ≤ (2*(M:ℝ))/m := multiple_count prime.pos longBox mp
        _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr np)
          (by exact_mod_cast (mem_Ico.mp (shortBox hm)).1)
    have card : (R.card:ℝ) ≤ N := by
      have k := card_le_card shortBox
      rw [Nat.card_Ico,show 2*N-N=N by omega] at k
      exact_mod_cast k
    calc
      _ ≤ ∑ m∈R,|∑ c∈T.filter (fun c => ¬ m.Coprime c),headPayoff n A B terminal C m c| :=
        abs_sum_le_sum_abs _ _
      _ ≤ (R.card:ℝ)*(2*(M:ℝ)/N) := (sum_le_sum mBound).trans_eq (by simp)
      _ ≤ (N:ℝ)*(2*(M:ℝ)/N) := mul_le_mul_of_nonneg_right card (by positivity)
      _ = _ := by rw [← cast_axis]; field_simp; rfl
  have subtract : headContribution n A B s terminal k =
      (∑ m∈R,∑ c∈T,headPayoff n A B terminal C m c)-correction :=
    eq_sub_of_add_eq split
  rw [subtract]
  exact (abs_sub _ _).trans (add_le_add (by simpa only [mul_assoc] using full) correctionCap)

#print axioms head_price_point

end
end OppermannP2.ShiftedSingletonRay
