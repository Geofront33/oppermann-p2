import TiedFoldLocalPositive800
import ShiftedTiedFoldPaid

/-! Reuse the old diagonal and inverse moments and insert the local
prime-factor bound at every high short-axis bin. -/

namespace OppermannP2.TiedFoldMoment800

open Finset Real TentTailCount
open LegendreP2.DyadicPrimeMass (Theta4)
open ShiftedWitnessedFoldMoments
  (boundary divisors divisor_wheel divisor_limits density density_nonneg density_le_one
    diagonalCapOfMass inverseCapOfMass tiedDivisors divisorsAt divisor_wheel_at
    divisor_limits_at densityAt density_nonneg_at density_le_one_at live_long_at)
open ShiftedWitnessedFoldPaid (divisorMass32 divisorMass94)
open ScoreSieveCoprime (TiedPrime tiedEligible tied_fold_mass tied_prime_price32 tied_prime_price94)
open private sum_divisor_comm live_long from ShiftedWitnessedFoldMoments
open LegendreP2.FullScore (Cell)
open EulerScoreLaw (law delta)
open ScoreSievePhysicalAxes (ordinarySet)
open ScoreSieveDyadicBudget (gross)
open ScoreSieveCoprime (eligible dividedAxis mem_dividedAxis quotientBase quotientBase_pos
  dividedAxis_box divisor_lt_axis)
open ShiftedTailTransport (tailRowsAt tailColsAt witnessedTailColsAt)
open ShiftedActualProjection (longCoordinatesAt)
open OccupiedSupport (boxesAt)
open PrefixCrossedMomentsAudit (dyad G)
open TailHeight (height2 height2_log)
open ShiftedFoldAggregate (point_price diagonalMultiplier positiveMultiplier inverseMultiplier inverseMoment)
open ShiftedFoldTensor (quotientPrice)
open ShiftedIdentityMoments (positiveMoment)
open ShiftedFoldMoments (diagonalWeight)
open private short_read_at long_read_at from ShiftedTailTransport
open private dyad_pos from OppermannP2.Analytic.HeadTail.PrefixCrossedMomentsAudit
open private G_pos from OppermannP2.Analytic.HeadTail.PrefixCrossedMomentsAudit
open scoped Classical

noncomputable section

def positiveCap (h mass : ℝ) : ℝ :=
  dyad (0.275*h)*G (1/2)*(mass*G (1/2)*dyad (0.062*h)+
    (0.21*exp (delta/2))*dyad (0.0528*h)*(0.0344*h+1))

def body (n : ℕ) (mass32 mass94 : ℝ) : ℝ :=
  let h := height2 n
  (3.464102*diagonalMultiplier h*dyad (-h/4))*diagonalCapOfMass h mass32+
    (10.392306*positiveMultiplier h*dyad (-3*h/8))*positiveCap h mass32+
    (41.03246*inverseMultiplier h*dyad (-3*h/4))*inverseCapOfMass n mass94

def diagonalCapAt (h b mass : ℝ) : ℝ :=
  mass*((HeadTailDiagonal.plateau 45 0.4949 h (0.55*h)+1+G (3/2))*
    dyad (b*h/2)*G (1/2)*sqrt (8+log 2*((0.55*h+h/2+1)/2-b*h+G (1/2))))

def positiveCapAt (h b mass : ℝ) : ℝ :=
  dyad (0.275*h)*G (1/2)*(mass*G (1/2)*dyad (0.062*h)+
    (0.21*exp (delta/2))*dyad ((gross-b)*h/2)*max 0 ((3*(gross-b)/2-31/250)*h+1))

def inverseCapAt (n : ℕ) (b mass : ℝ) : ℝ :=
  let h := height2 n
  (dyad ((5/4:ℝ)*(gross*h)+(1/4:ℝ)*ShiftedFoldStripMoments.top n b)*G (5/4)*G (1/4))*mass

def bodyAt (n : ℕ) (b mass32 mass94 : ℝ) : ℝ :=
  let h := height2 n
  (3.464102*diagonalMultiplier h*dyad (-h/4))*diagonalCapAt h b mass32+
    (10.392306*positiveMultiplier h*dyad (-3*h/8))*positiveCapAt h b mass32+
    (41.03246*inverseMultiplier h*dyad (-3*h/4))*inverseCapAt n b mass94

/-- Aggregate the price of any retained family of witnessed quotients. -/
theorem sum_prices_of_mass_at {n A B : ℕ} {terminal : ℕ → ℤ} {includeEmpty : Bool}
    {mass32 mass94 b : ℝ}
    (theta : Theta4) (xp : 0 < reference n) (height : 800 ≤ height2 n) (large : 3 ≤ cutoff n)
    (split0 : 0 ≤ b) (splitUpper : b ≤ 0.467)
    (markCut : (gross-b)/2 ≤ (31/250:ℝ))
    (positiveEdge : 10 ≤ ((31/250:ℝ)-(gross-b))*logReference n-delta)
    (choices : ∀ q ∈ ordinarySet (reference n), ∃ w > 0, (terminal q,w) ∈ law q)
    (T : Finset Cell) (covered : T⊆boxesAt n 0 b terminal)
    (E : Cell → Finset ℕ) (support : ∀ k∈T,E k ⊆ divisorsAt n b terminal k includeEmpty)
    (square : ∀ k∈T, ∀ e∈E k, Squarefree e)
    (massNonneg : 0 ≤ mass32)
    (bound32 : (∑ e∈T.biUnion E, (e:ℝ)^(-(3/2):ℝ)) ≤ mass32)
    (bound94 : (∑ e∈T.biUnion E, (e:ℝ)^(-(9/4):ℝ)) ≤ mass94)
    (radius : 0.4949*dyad (height2 n/2) ≤ (halfRadius (B-A):ℝ)) :
    (∑ k∈T,∑ e∈E k,quotientPrice n A B e (2^k.1) (2^k.2)
      (1/quotientBase (2^k.1) e) (densityAt n b terminal e k)) ≤
      ((halfRadius (B-A):ℝ)/logReference n)*bodyAt n b mass32 mass94 := by
  let h := height2 n
  let r : ℝ := halfRadius (B-A)
  let L := logReference n
  let F := T.biUnion E
  let boxes (e : ℕ) := T.filter fun k => e∈E k
  let d := 3.464102*diagonalMultiplier h*dyad (-h/4)
  let p := 10.392306*positiveMultiplier h*dyad (-3*h/8)
  let u := 41.03246*inverseMultiplier h*dyad (-3*h/4)
  let D (e : ℕ) (k : Cell) := (e:ℝ)^(-(3/2):ℝ)*diagonalWeight r k
  let P (e : ℕ) (k : Cell) := (e:ℝ)^(-(3/2):ℝ)*positiveMoment (densityAt n b terminal e k) k
  let I (e : ℕ) (k : Cell) := (e:ℝ)^(-(9/4):ℝ)*inverseMoment (densityAt n b terminal e k) k
  have logHeight : 220 ≤ logReference n := by
    have L := mul_le_mul_of_nonneg_right height (log_nonneg (by norm_num : (1:ℝ)≤2))
    rw [height2_log] at L
    linarith only [L,Real.log_two_gt_d9]
  have L0 : 0 < L := (by norm_num : (0:ℝ) < 220).trans_le logHeight
  have s0 : 0 ≤ r/L := div_nonneg (Nat.cast_nonneg _) L0.le
  have d0 : 0 ≤ d := by unfold d diagonalMultiplier; rw [height2_log]; positivity [dyad_pos (-h/4),L0]
  have p0 : 0 ≤ p := by unfold p positiveMultiplier; rw [height2_log]; positivity [dyad_pos (-3*h/8),L0]
  have u0 : 0 ≤ u := by unfold u inverseMultiplier; rw [height2_log]; positivity [dyad_pos (-3*h/4),L0]
  have entry (k : Cell) (hk : k∈T) (e : ℕ) (he : e∈E k) :
      quotientPrice n A B e (2^k.1) (2^k.2) (1/quotientBase (2^k.1) e) (densityAt n b terminal e k) ≤
        (r/L)*(d*D e k+p*P e k+u*I e k) := by
    have ep := (by decide : 0 < 4001).trans_le (divisor_wheel_at (support k hk he)).1
    have lim := divisor_limits_at large (support k hk he)
    exact point_price k xp (le_trans (by norm_num) logHeight) (height2_log n).symm
      (density_nonneg_at n b terminal e k) ep lim.1 lim.2 radius
  have included (e : ℕ) (_he : e∈F) : boxes e ⊆ boxesAt n 0 b terminal :=
    (filter_subset _ _).trans covered
  have uunit (k : Cell) (hk : k∈T) (e : ℕ) (he : e∈E k) : densityAt n b terminal e k ≤ 1 :=
    density_le_one_at large (b:=b) ((by decide : 0 < 4001).trans_le (divisor_wheel_at (support k hk he)).1) k
  have dsum : (∑ k∈T,∑ e∈E k,D e k) ≤ diagonalCapAt h b mass32 := by
    rw [sum_divisor_comm]
    change (∑ e∈F,∑ k∈boxes e,D e k) ≤ _
    simp only [D,←mul_sum]
    exact ShiftedFoldStripMoments.diagonal_sum_of_mass (le_trans (by norm_num) logHeight)
      split0 (splitUpper.trans (by norm_num)) splitUpper
      choices F boxes bound32 included radius
  have psum : (∑ k∈T,∑ e∈E k,P e k) ≤ positiveCapAt h b mass32 := by
    apply TiedFoldLocalPositive800.positive_sum_at theta (le_trans (by norm_num) logHeight)
      splitUpper markCut positiveEdge choices T E covered
      (fun k hk e he => (by decide : 1<4001).trans_le (divisor_wheel_at (support k hk he)).1) square
      (fun k hk _ he => live_long_at (support k hk he)) uunit massNonneg
    intro k hk
    exact (sum_le_sum_of_subset_of_nonneg (fun e he => mem_biUnion.mpr ⟨k,hk,he⟩)
      (fun _ _ _ => by positivity)).trans bound32
  have isum : (∑ k∈T,∑ e∈E k,I e k) ≤ inverseCapAt n b mass94 := by
    rw [sum_divisor_comm]
    change (∑ e∈F,∑ k∈boxes e,I e k) ≤ _
    simp only [I,inverseMoment,←mul_sum,show (1.5:ℝ)=3/2 by norm_num]
    let cap := dyad ((5/4:ℝ)*(gross*h)+(1/4:ℝ)*ShiftedFoldStripMoments.top n b)*G (5/4)*G (1/4)
    have cap0 : 0 ≤ cap := by
      unfold cap
      exact mul_nonneg
        (mul_nonneg (dyad_pos _).le (G_pos (s:=5/4) (by norm_num)).le)
        (G_pos (s:=1/4) (by norm_num)).le
    have per (e : ℕ) (he : e∈F) :
        (∑ k∈boxes e,densityAt n b terminal e k*dyad ((5/4:ℝ)*k.1+(3/2:ℝ)*k.2)) ≤ cap := by
      have shortSupport (k : Cell) (hk : k∈boxes e) :
          (k.2:ℝ) ≤ ShiftedFoldStripMoments.top n b - 0 := by
        simpa only [sub_zero,ShiftedFoldStripMoments.top,show gross=(0.55:ℝ) by norm_num [gross]]
          using (OccupiedBoxGeometry.box_bounds_at (le_trans (by norm_num) logHeight)
            splitUpper choices (included e he hk)).2.1
      have mom := ShiftedFoldStripMoments.box_moment (a:=5/4) (t:=1/4)
        (le_trans (by norm_num) logHeight) splitUpper choices (by norm_num) (by norm_num)
        (boxes e) (included e he) shortSupport (rho:=densityAt n b terminal e)
        (fun k hk => uunit k (mem_filter.mp hk).1 e (mem_filter.mp hk).2)
      simpa only [cap,h,show (5/4+1/4:ℝ)=3/2 by norm_num,mul_zero,dyad,Real.rpow_zero,mul_one]
        using mom
    calc
      _ ≤ ∑ e∈F,(e:ℝ)^(-(9/4):ℝ)*cap := sum_le_sum (fun e he =>
        mul_le_mul_of_nonneg_left (per e he) (rpow_nonneg (Nat.cast_nonneg _) _))
      _ = cap*(∑ e∈F,(e:ℝ)^(-(9/4):ℝ)) := by rw [mul_comm cap,sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left bound94 cap0
  refine (sum_le_sum (fun k hk => sum_le_sum (entry k hk))).trans ?_
  simp only [sum_add_distrib,←mul_sum]
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left dsum d0) (mul_le_mul_of_nonneg_left psum p0))
    (mul_le_mul_of_nonneg_left isum u0)) s0


/-- Aggregate the price of any retained family of witnessed quotients. -/
theorem sum_prices_of_mass {n A B : ℕ} {terminal : ℕ → ℤ} {includeEmpty : Bool}
    {mass32 mass94 : ℝ}
    (theta : Theta4) (xp : 0 < reference n) (height : 800 ≤ height2 n) (large : 3 ≤ cutoff n)
    (choices : ∀ q ∈ ordinarySet (reference n), ∃ w > 0, (terminal q,w) ∈ law q)
    (T : Finset Cell) (covered : T⊆boxesAt n 0 boundary terminal)
    (E : Cell → Finset ℕ) (support : ∀ k∈T,E k ⊆ divisors n terminal k includeEmpty)
    (square : ∀ k∈T, ∀ e∈E k, Squarefree e)
    (massNonneg : 0 ≤ mass32)
    (bound32 : (∑ e∈T.biUnion E, (e:ℝ)^(-(3/2):ℝ)) ≤ mass32)
    (bound94 : (∑ e∈T.biUnion E, (e:ℝ)^(-(9/4):ℝ)) ≤ mass94)
    (radius : 0.4949*dyad (height2 n/2) ≤ (halfRadius (B-A):ℝ)) :
    (∑ k∈T,∑ e∈E k,quotientPrice n A B e (2^k.1) (2^k.2)
      (1/quotientBase (2^k.1) e) (density n terminal e k)) ≤
      ((halfRadius (B-A):ℝ)/logReference n)*body n mass32 mass94 := by
  let h := height2 n
  let r : ℝ := halfRadius (B-A)
  let L := logReference n
  let F := T.biUnion E
  let boxes (e : ℕ) := T.filter fun k => e∈E k
  let d := 3.464102*diagonalMultiplier h*dyad (-h/4)
  let p := 10.392306*positiveMultiplier h*dyad (-3*h/8)
  let u := 41.03246*inverseMultiplier h*dyad (-3*h/4)
  let D (e : ℕ) (k : Cell) := (e:ℝ)^(-(3/2):ℝ)*diagonalWeight r k
  let P (e : ℕ) (k : Cell) := (e:ℝ)^(-(3/2):ℝ)*positiveMoment (density n terminal e k) k
  let I (e : ℕ) (k : Cell) := (e:ℝ)^(-(9/4):ℝ)*inverseMoment (density n terminal e k) k
  have logHeight : 220 ≤ logReference n := by
    have L := mul_le_mul_of_nonneg_right height (log_nonneg (by norm_num : (1:ℝ)≤2))
    rw [height2_log] at L
    linarith only [L,Real.log_two_gt_d9]
  have L0 : 0 < L := (by norm_num : (0:ℝ) < 220).trans_le logHeight
  have s0 : 0 ≤ r/L := div_nonneg (Nat.cast_nonneg _) L0.le
  have d0 : 0 ≤ d := by unfold d diagonalMultiplier; rw [height2_log]; positivity [dyad_pos (-h/4),L0]
  have p0 : 0 ≤ p := by unfold p positiveMultiplier; rw [height2_log]; positivity [dyad_pos (-3*h/8),L0]
  have u0 : 0 ≤ u := by unfold u inverseMultiplier; rw [height2_log]; positivity [dyad_pos (-3*h/4),L0]
  have entry (k : Cell) (hk : k∈T) (e : ℕ) (he : e∈E k) :
      quotientPrice n A B e (2^k.1) (2^k.2) (1/quotientBase (2^k.1) e) (density n terminal e k) ≤
        (r/L)*(d*D e k+p*P e k+u*I e k) := by
    have ep := (by decide : 0 < 4001).trans_le (divisor_wheel (support k hk he)).1
    have lim := divisor_limits large (support k hk he)
    exact point_price k xp (le_trans (by norm_num) logHeight) (height2_log n).symm
      (density_nonneg n terminal e k) ep lim.1 lim.2 radius
  have wheelF (e : ℕ) (he : e∈F) : 4001 ≤ e ∧ e.Coprime 210 := by
    obtain ⟨k,hk,div⟩ := mem_biUnion.mp he
    exact divisor_wheel (support k hk div)
  have included (e : ℕ) (_he : e∈F) : boxes e ⊆ boxesAt n 0 boundary terminal :=
    (filter_subset _ _).trans covered
  have uunit (k : Cell) (hk : k∈T) (e : ℕ) (he : e∈E k) : density n terminal e k ≤ 1 :=
    density_le_one large ((by decide : 0 < 4001).trans_le (divisor_wheel (support k hk he)).1) k
  have dsum : (∑ k∈T,∑ e∈E k,D e k) ≤ diagonalCapOfMass h mass32 := by
    rw [sum_divisor_comm]
    change (∑ e∈F,∑ k∈boxes e,D e k) ≤ _
    simp only [D,←mul_sum]
    exact ShiftedFoldStripMoments.diagonal_sum_of_mass (le_trans (by norm_num) logHeight)
      (by norm_num [boundary]) (by norm_num [boundary]) (by norm_num [boundary])
      choices F boxes bound32 included radius
  have psum : (∑ k∈T,∑ e∈E k,P e k) ≤ positiveCap h mass32 := by
    apply TiedFoldLocalPositive800.positive_sum theta height (le_trans (by norm_num) logHeight) choices T E covered
      (fun k hk e he => (by decide : 1<4001).trans_le (divisor_wheel (support k hk he)).1) square
      (fun k hk _ he => live_long (support k hk he)) uunit massNonneg
    intro k hk
    exact (sum_le_sum_of_subset_of_nonneg (fun e he => mem_biUnion.mpr ⟨k,hk,he⟩)
      (fun _ _ _ => by positivity)).trans bound32
  have isum : (∑ k∈T,∑ e∈E k,I e k) ≤ inverseCapOfMass n mass94 := by
    rw [sum_divisor_comm]
    change (∑ e∈F,∑ k∈boxes e,I e k) ≤ _
    simp only [I,inverseMoment,←mul_sum,show (1.5:ℝ)=3/2 by norm_num]
    exact ShiftedFoldStripMoments.inverse_sum_of_mass (le_trans (by norm_num) logHeight)
      choices F boxes (fun e he => (wheelF e he).1) included
      (fun _ _ k hk => live_long (support k (mem_filter.mp hk).1 (mem_filter.mp hk).2))
      (fun e _ k hk => uunit k (mem_filter.mp hk).1 e (mem_filter.mp hk).2) bound94
  refine (sum_le_sum (fun k hk => sum_le_sum (entry k hk))).trans ?_
  simp only [sum_add_distrib,←mul_sum]
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left dsum d0) (mul_le_mul_of_nonneg_left psum p0))
    (mul_le_mul_of_nonneg_left isum u0)) s0


theorem sum_tied_prices {n A B : ℕ} {terminal : ℕ → ℤ} {includeEmpty : Bool}
    (theta : Theta4) (xp : 0 < reference n) (height : 800 ≤ height2 n) (large : 3 ≤ cutoff n)
    (choices : ∀ q ∈ ordinarySet (reference n), ∃ w > 0, (terminal q,w) ∈ law q)
    (T : Finset Cell) (covered : T⊆boxesAt n 0 boundary terminal)
    (radius : 0.4949*dyad (height2 n/2) ≤ (halfRadius (B-A):ℝ)) :
    (∑ k∈T,∑ e∈tiedDivisors n terminal k includeEmpty,quotientPrice n A B e (2^k.1) (2^k.2)
      (1/quotientBase (2^k.1) e) (density n terminal e k)) ≤
      ((halfRadius (B-A):ℝ)/logReference n)*body n divisorMass32 divisorMass94 := by
  let E := fun k => tiedDivisors n terminal k includeEmpty
  have onSupport (e : ℕ) (he : e∈T.biUnion E) : e≠1 ∧ Squarefree e ∧ tiedEligible e := by
    obtain ⟨k,_,hk⟩ := mem_biUnion.mp he
    obtain ⟨divisor,squarefree,tied⟩ := mem_filter.mp hk
    have large := (divisor_wheel divisor).1
    exact ⟨by omega,squarefree,tied⟩
  have mass (power P : ℝ)
      (pay : ∀ S : Finset ℕ, (∀ p∈S,TiedPrime p) → (∑ p∈S,(p:ℝ)^(-power)) ≤ P) (small : P < 2) :=
    tied_fold_mass (fun he => (onSupport 1 he).1 rfl)
      (fun e he => (onSupport e he).2.1) (fun e he => (onSupport e he).2.2) pay small
  exact sum_prices_of_mass theta xp height large choices T covered E (fun _ _ => filter_subset _ _)
    (fun k hk e he => (mem_filter.mp he).2.1) (by norm_num [divisorMass32])
    (mass (3/2) _ (tied_prime_price32 theta) (by norm_num))
    (mass (9/4) _ (tied_prime_price94 theta) (by norm_num)) radius

#print axioms sum_prices_of_mass_at
#print axioms sum_prices_of_mass
#print axioms sum_tied_prices

end
end OppermannP2.TiedFoldMoment800
