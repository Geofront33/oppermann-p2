import ShiftedFoldGeometry
import ShiftedFoldMoments

/-! For a small Möbius divisor the top of the short axis is absent.
Both frequency moments can therefore use the same truncated geometric
series. Large divisors instead pay one inverse-power tail. -/

namespace OppermannP2.ShiftedFoldStripMoments

open Finset Real TentTailCount
open ScoreSievePhysicalAxes (ordinarySet)
open ScoreSieveDyadicBudget (gross wheel_three_halves)
open ScoreSieveCoprime (dividedAxis mem_dividedAxis)
open EulerScoreLaw (law delta)
open TailHeight (height2)
open LegendreP2.FullScore (Cell)
open OccupiedSupport (boxesAt)
open ShiftedActualProjection (longCoordinatesAt)
open ShiftedFoldMoments (diagonalWeight G_three_halves low_fold_positive_mass low_fold_inverse_mass positive_large_tail
  inverse_large_tail G_half G_quarter G_five_quarters)
open PrefixCrossedMomentsAudit (dyad G)
open HeadTailWindowMoment (mixed_from_short)
open private dyad_pos G_pos from OppermannP2.Analytic.HeadTail.PrefixCrossedMomentsAudit
open private geometric_from_top from OppermannP2.Analytic.HeadTail.HeadTailDiagonalAudit
open scoped Classical

noncomputable section

def edge (n : ℕ) (b sigma : ℝ) : ℝ :=
  ((gross-b)/2-sigma)*logReference n-delta

def top (n : ℕ) (b : ℝ) : ℝ := (3*(gross-b)/2)*height2 n

/-- Small divisor support excludes all short bins in the top strip. -/
theorem small_live_short_le {n e : ℕ} {terminal : ℕ → ℤ} {k : Cell}
    {b sigma : ℝ} (height : 1 ≤ logReference n) (bhi : b ≤ 0.467)
    (choices : ∀ q ∈ ordinarySet (reference n), ∃ w > 0, (terminal q,w) ∈ law q)
    (shortCut : (31/250:ℝ) < 3*(gross-b)/2-sigma)
    (longCut : (gross-b)/2-sigma ≤ (31/250:ℝ))
    (he : 1 < e) (live : (dividedAxis (longCoordinatesAt n b terminal k) e).Nonempty)
    (small : (e:ℝ) < exp (edge n b sigma)) :
    (k.2:ℝ) ≤ top n b-sigma*height2 n := by
  obtain ⟨z,hz⟩ := live
  have col := (mem_dividedAxis (by omega : 0 < e)).mp hz
  by_contra! far
  have near : top n b-(k.2:ℝ) ≤ sigma*height2 n := by linarith only [far]
  exact (not_le_of_gt small) (ShiftedFoldGeometry.long_divisor_ge_edge height bhi choices
    shortCut longCut near col he (dvd_mul_right e z))

private theorem short_geometric (I : Finset ℕ) {t B C : ℝ} (tp : 0 < t)
    (cap : ∀ j∈I,(j:ℝ) ≤ B-C) :
    (∑ j∈I,dyad (-t*(B-j))) ≤ G t*dyad (-t*C) := by
  have bound := geometric_from_top I (c:=-t*B) (v:=-t*C) tp
    (fun j hj => by nlinarith only [mul_nonneg tp.le (sub_nonneg.mpr (cap j hj))])
  simpa only [show ∀ j : ℕ, t*(j:ℝ)+(-t*B)=-t*(B-j) by intro; ring] using bound

theorem box_moment {n : ℕ} {terminal : ℕ → ℤ} {b a t C : ℝ}
    (height : 1 ≤ logReference n) (bhi : b ≤ 0.467)
    (choices : ∀ q ∈ ordinarySet (reference n), ∃ w > 0, (terminal q,w) ∈ law q)
    (ap : 0 < a) (tp : 0 < t) (T : Finset Cell) (included : T⊆boxesAt n 0 b terminal)
    (cap : ∀ k∈T,(k.2:ℝ) ≤ top n b-C)
    {rho : Cell → ℝ} (unit : ∀ k∈T,rho k ≤ 1) :
    (∑ k∈T,rho k*dyad (a*k.1+(a+t)*k.2)) ≤
      (dyad (a*(gross*height2 n)+t*top n b)*G a)*(G t*dyad (-t*C)) := by
  apply mixed_from_short T ap
    (fun k hk => by simpa only [show gross=(0.55:ℝ) by norm_num [gross]]
      using (OccupiedBoxGeometry.box_bounds_at height bhi choices (included hk)).2.2)
    (profile:=fun _ => 1) unit (fun _ _ => zero_le_one)
  simpa only [one_mul] using short_geometric (T.image Prod.snd) tp
    (fun j hj => by obtain ⟨k,hk,rfl⟩ := mem_image.mp hj; exact cap k hk)

/-- Both every small-divisor box and the two divisor sums are bounded
with one strip and no prime mass estimate. -/
theorem strip_moment {n : ℕ} {terminal : ℕ → ℤ} {b sigma a t s smallMass largeMass : ℝ}
    (height : 1 ≤ logReference n) (bhi : b ≤ 0.467)
    (choices : ∀ q ∈ ordinarySet (reference n), ∃ w > 0, (terminal q,w) ∈ law q)
    (shortCut : (31/250:ℝ) < 3*(gross-b)/2-sigma)
    (longCut : (gross-b)/2-sigma ≤ (31/250:ℝ))
    (ap : 0 < a) (tp : 0 < t) (E : Finset ℕ) (T : ℕ → Finset Cell)
    (nonidentity : ∀ e∈E,1 < e) (included : ∀ e∈E,T e⊆boxesAt n 0 b terminal)
    (live : ∀ e∈E,∀ k∈T e,(dividedAxis (longCoordinatesAt n b terminal k) e).Nonempty)
    {rho : ℕ → Cell → ℝ} (unit : ∀ e∈E,∀ k∈T e,rho e k ≤ 1)
    (hsmall : (∑ e∈E.filter (fun e : ℕ => (e:ℝ) < exp (edge n b sigma)),(e:ℝ)^(-s)) ≤ smallMass)
    (hlarge : (∑ e∈E.filter (fun e : ℕ => ¬ (e:ℝ) < exp (edge n b sigma)),(e:ℝ)^(-s)) ≤ largeMass) :
    (∑ e∈E,(e:ℝ)^(-s)*∑ k∈T e,rho e k*dyad (a*k.1+(a+t)*k.2)) ≤
      (dyad (a*(gross*height2 n)+t*top n b)*G a*G t)*
        (smallMass*dyad (-t*(sigma*height2 n))+largeMass) := by
  let S := fun e : ℕ => (e:ℝ) < exp (edge n b sigma)
  let W := dyad (-t*(sigma*height2 n))
  let Q := dyad (a*(gross*height2 n)+t*top n b)*G a*G t
  have W0 : 0 ≤ W := (dyad_pos _).le
  have Q0 : 0 ≤ Q := mul_nonneg (mul_nonneg (dyad_pos _).le (G_pos ap).le) (G_pos tp).le
  have term (e : ℕ) (he : e∈E) :
      (∑ k∈T e,rho e k*dyad (a*k.1+(a+t)*k.2)) ≤ if S e then Q*W else Q := by
    split
    · rename_i small
      have cap (k : Cell) (hk : k∈T e) :=
        small_live_short_le height bhi choices shortCut longCut (nonidentity e he) (live e he k hk) small
      exact (box_moment height bhi choices ap tp (T e) (included e he) cap (unit e he)).trans_eq
        (by dsimp only [Q,W]; ring)
    · have cap (k : Cell) (hk : k∈T e) : (k.2:ℝ) ≤ top n b - 0 := by
        simpa only [sub_zero,top,show gross=(0.55:ℝ) by norm_num [gross]]
          using (OccupiedBoxGeometry.box_bounds_at height bhi choices (included e he hk)).2.1
      exact (box_moment height bhi choices ap tp (T e) (included e he) cap (unit e he)).trans_eq
        (by simp only [mul_zero,dyad,Real.rpow_zero,mul_one,Q])
  refine (sum_le_sum (fun e he => mul_le_mul_of_nonneg_left (term e he)
    (rpow_nonneg (Nat.cast_nonneg _) _))).trans ?_
  rw [←sum_filter_add_sum_filter_not E S]
  have smallEq : (∑ e∈E.filter S,(e:ℝ)^(-s)*(if S e then Q*W else Q)) =
      (∑ e∈E.filter S,(e:ℝ)^(-s))*(Q*W) := by
    rw [sum_mul]
    exact sum_congr rfl (fun e he => by rw [ite_eq_left (mem_filter.mp he).2])
  have largeEq : (∑ e∈E.filter (fun e => ¬S e),(e:ℝ)^(-s)*(if S e then Q*W else Q)) =
      (∑ e∈E.filter (fun e => ¬S e),(e:ℝ)^(-s))*Q := by
    rw [sum_mul]
    exact sum_congr rfl (fun e he => by rw [ite_eq_right (mem_filter.mp he).2])
  rw [smallEq,largeEq]
  change _ ≤ Q*(smallMass*W+largeMass)
  exact (add_le_add (mul_le_mul_of_nonneg_right hsmall (mul_nonneg Q0 W0))
    (mul_le_mul_of_nonneg_right hlarge Q0)).trans_eq (by ring)

abbrev edge1230 (n : ℕ) : ℝ := 0.0303*logReference n-delta

/-- The inverse moment, paid from one strip in the actual short-axis support. -/
theorem inverse_sum_at {n : ℕ} {terminal : ℕ → ℤ} {mass b : ℝ}
    (height : 1 ≤ logReference n) (bhi : b ≤ 0.467)
    (choices : ∀ q ∈ ordinarySet (reference n), ∃ w > 0, (terminal q,w) ∈ law q)
    (shortCut : (31/250:ℝ) < 3*(gross-b)/2-0.0225)
    (longCut : (gross-b)/2-0.0225 ≤ (31/250:ℝ)) (edgeFloor : 4 ≤ edge n b 0.0225)
    (E : Finset ℕ) (T : ℕ → Finset Cell) (nonidentity : ∀ e∈E,1 < e)
    (included : ∀ e∈E,T e⊆boxesAt n 0 b terminal)
    (live : ∀ e∈E,∀ k∈T e,(dividedAxis (longCoordinatesAt n b terminal k) e).Nonempty)
    {rho : ℕ → Cell → ℝ} (unit : ∀ e∈E,∀ k∈T e,rho e k ≤ 1)
    (massBound : (∑ e∈E, (e:ℝ)^(-(9/4):ℝ)) ≤ mass) :
    (∑ e∈E,(e:ℝ)^(-(9/4):ℝ)*∑ k∈T e,rho e k*dyad ((5/4:ℝ)*k.1+(3/2:ℝ)*k.2)) ≤
      (dyad ((5/4:ℝ)*(gross*height2 n)+(1/4:ℝ)*top n b)*G (5/4)*G (1/4))*
        (mass*dyad (-0.005625*height2 n)+2*exp (-(5/4:ℝ)*edge n b 0.0225)) := by
  have fold := strip_moment (s:=9/4) (a:=5/4) (t:=1/4) (sigma:=0.0225)
    height bhi choices shortCut longCut (by norm_num) (by norm_num) E T nonidentity included live unit
    ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)).trans massBound)
    (inverse_large_tail _ edgeFloor (fun e he => le_of_not_gt (mem_filter.mp he).2))
  simpa only [show (5/4+1/4:ℝ)=3/2 by norm_num,
    show -(1/4:ℝ)*(0.0225*height2 n)=-0.005625*height2 n by ring] using fold

private theorem edge_eq (n : ℕ) : edge n 0.4444 0.0225 = edge1230 n := by
  unfold edge edge1230
  norm_num [gross]

private theorem top_eq (n : ℕ) : top n 0.4444 = 0.1584*height2 n := by
  unfold top
  norm_num [gross]

/-- Positive-frequency fold bound at the new long cap. The small-divisor
factor only uses the part of the short axis that can actually be live. -/
theorem positive_sum_1230 {n : ℕ} {terminal : ℕ → ℤ}
    (height : 133 ≤ logReference n)
    (choices : ∀ q ∈ ordinarySet (reference n), ∃ w > 0, (terminal q,w) ∈ law q)
    (E : Finset ℕ) (T : ℕ → Finset Cell) (wheel : ∀ e∈E,4001 ≤ e)
    (included : ∀ e∈E,T e⊆boxesAt n 0 0.4444 terminal)
    (live : ∀ e∈E,∀ k∈T e,(dividedAxis (longCoordinatesAt n 0.4444 terminal k) e).Nonempty)
    {rho : ℕ → Cell → ℝ} (unit : ∀ e∈E,∀ k∈T e,rho e k ≤ 1) :
    (∑ e∈E,(e:ℝ)^(-(3/2):ℝ)*∑ k∈T e,rho e k*dyad ((1/2:ℝ)*k.1+k.2)) ≤
      (dyad (0.3542*height2 n)*G (1/2)^2)*
        (0.032*dyad (-0.01125*height2 n)+3*exp (-edge1230 n/2)) := by
  have edge4 : 4 ≤ edge1230 n := by
    unfold edge1230
    norm_num [delta]
    linarith only [height]
  have fold := strip_moment (s:=3/2) (a:=1/2) (t:=1/2) (sigma:=0.0225)
    (le_trans (by norm_num) height) (by norm_num) choices (by norm_num [gross]) (by norm_num [gross])
    (by norm_num) (by norm_num) E T (fun e he => by have w := wheel e he; omega) included live unit
    (low_fold_positive_mass _ (fun e he => wheel e (mem_filter.mp he).1))
    (positive_large_tail _ (a:=edge n 0.4444 0.0225) (by rwa [edge_eq])
      (fun e he => le_of_not_gt (mem_filter.mp he).2))
  rw [show (1/2+1/2:ℝ)=1 by norm_num,edge_eq,top_eq] at fold
  simp only [one_mul] at fold
  have expo : (1/2:ℝ)*(gross*height2 n)+(1/2:ℝ)*(0.1584*height2 n) =
      0.3542*height2 n := by norm_num [gross]; ring
  have strip : -(1/2:ℝ)*(0.0225*height2 n) = -0.01125*height2 n := by ring
  rw [expo,strip] at fold
  exact fold.trans_eq (by ring)

/-- The inverse-frequency estimate uses a mass bound for the live divisor set. -/
theorem inverse_sum_of_mass {n : ℕ} {terminal : ℕ → ℤ} {mass : ℝ}
    (height : 133 ≤ logReference n)
    (choices : ∀ q ∈ ordinarySet (reference n), ∃ w > 0, (terminal q,w) ∈ law q)
    (E : Finset ℕ) (T : ℕ → Finset Cell) (wheel : ∀ e∈E,4001 ≤ e)
    (included : ∀ e∈E,T e⊆boxesAt n 0 0.4444 terminal)
    (live : ∀ e∈E,∀ k∈T e,(dividedAxis (longCoordinatesAt n 0.4444 terminal k) e).Nonempty)
    {rho : ℕ → Cell → ℝ} (unit : ∀ e∈E,∀ k∈T e,rho e k ≤ 1)
    (massBound : (∑ e∈E, (e:ℝ)^(-(9/4):ℝ)) ≤ mass) :
    (∑ e∈E,(e:ℝ)^(-(9/4):ℝ)*∑ k∈T e,rho e k*dyad ((5/4:ℝ)*k.1+(3/2:ℝ)*k.2)) ≤
      (dyad (0.7271*height2 n)*G (5/4)*G (1/4))*
        (mass*dyad (-0.005625*height2 n)+2*exp (-(5/4:ℝ)*edge1230 n)) := by
  have edge4 : 4 ≤ edge1230 n := by
    unfold edge1230
    norm_num [delta]
    linarith only [height]
  have fold := strip_moment (s:=9/4) (a:=5/4) (t:=1/4) (sigma:=0.0225)
    (le_trans (by norm_num) height) (by norm_num) choices (by norm_num [gross]) (by norm_num [gross])
    (by norm_num) (by norm_num) E T (fun e he => by have w := wheel e he; omega) included live unit
    ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)).trans massBound)
    (inverse_large_tail _ (a:=edge n 0.4444 0.0225) (by rwa [edge_eq])
      (fun e he => le_of_not_gt (mem_filter.mp he).2))
  rw [show (5/4+1/4:ℝ)=3/2 by norm_num,edge_eq,top_eq] at fold
  have expo : (5/4:ℝ)*(gross*height2 n)+(1/4:ℝ)*(0.1584*height2 n) =
      0.7271*height2 n := by norm_num [gross]; ring
  have strip : -(1/4:ℝ)*(0.0225*height2 n) = -0.005625*height2 n := by ring
  rwa [expo,strip] at fold

theorem inverse_sum_1230 {n : ℕ} {terminal : ℕ → ℤ}
    (height : 133 ≤ logReference n)
    (choices : ∀ q ∈ ordinarySet (reference n), ∃ w > 0, (terminal q,w) ∈ law q)
    (E : Finset ℕ) (T : ℕ → Finset Cell) (wheel : ∀ e∈E,4001 ≤ e)
    (included : ∀ e∈E,T e⊆boxesAt n 0 0.4444 terminal)
    (live : ∀ e∈E,∀ k∈T e,(dividedAxis (longCoordinatesAt n 0.4444 terminal k) e).Nonempty)
    {rho : ℕ → Cell → ℝ} (unit : ∀ e∈E,∀ k∈T e,rho e k ≤ 1) :
    (∑ e∈E,(e:ℝ)^(-(9/4):ℝ)*∑ k∈T e,rho e k*dyad ((5/4:ℝ)*k.1+(3/2:ℝ)*k.2)) ≤
      (dyad (0.7271*height2 n)*G (5/4)*G (1/4))*
        (0.000026*dyad (-0.005625*height2 n)+2*exp (-(5/4:ℝ)*edge1230 n)) :=
  inverse_sum_of_mass height choices E T wheel included live unit (low_fold_inverse_mass E wheel)

/-- Separate the geometric diagonal bound from the divisor support mass. -/
theorem diagonal_sum_of_mass {n : ℕ} {terminal : ℕ → ℤ} {b mass : ℝ}
    (height : 1 ≤ logReference n) (b0 : 0 ≤ b) (bhi : b ≤ 1/2) (bgeom : b ≤ 0.467)
    (choices : ∀ q ∈ ordinarySet (reference n), ∃ w > 0, (terminal q,w) ∈ law q)
    (E : Finset ℕ) (T : ℕ → Finset Cell)
    (massBound : (∑ e∈E,(e:ℝ)^(-(3/2):ℝ)) ≤ mass)
    (included : ∀ e∈E,T e⊆boxesAt n 0 b terminal)
    {r : ℝ} (rad : 0.4949*dyad (height2 n/2) ≤ r) :
    let h := height2 n
    (∑ e∈E,(e:ℝ)^(-(3/2):ℝ)*∑ k∈T e,diagonalWeight r k) ≤
      mass*((HeadTailDiagonal.plateau 45 0.4949 h (0.55*h)+1+G (3/2))*
        dyad (b*h/2)*G (1/2)*
        sqrt (8+log 2*((0.55*h+h/2+1)/2-b*h+G (1/2)))) := by
  let h := height2 n
  let B := (HeadTailDiagonal.plateau 45 0.4949 h (0.55*h)+1+G (3/2))*
    dyad (b*h/2)*G (1/2)*sqrt (8+log 2*((0.55*h+h/2+1)/2-b*h+G (1/2)))
  have h0 : 0 ≤ h := div_nonneg ((by norm_num : (0:ℝ) ≤ 1).trans height)
    (log_nonneg (by norm_num))
  have lg : 0 ≤ log (2:ℝ) := log_nonneg (by norm_num)
  have area (e : ℕ) (he : e∈E) (k : Cell) (hk : k∈T e) : (k.1:ℝ)+k.2 ≤ 0.55*h :=
    (OccupiedBoxGeometry.box_bounds_at height bgeom choices (included e he hk)).2.2
  have long (e : ℕ) (he : e∈E) (k : Cell) (hk : k∈T e) : (k.1:ℝ) ≤ b*h :=
    (OccupiedBoxGeometry.box_bounds_at height bgeom choices (included e he hk)).1
  have per (e : ℕ) (he : e∈E) : (∑ k∈T e,diagonalWeight r k) ≤ B := by
    have d := HeadTailDiagonal.sum_diagonal_jensen (T e) (by norm_num : (0:ℝ) < 3/2)
      (by norm_num : (0:ℝ) < 0.4949) (by norm_num : (0.4949:ℝ) ≤ 45)
      (mul_nonneg b0 h0)
      (mul_le_mul_of_nonneg_right (bhi.trans (by norm_num)) h0)
      ((mul_le_mul_of_nonneg_right bhi h0).trans_eq (by ring))
      (by norm_num : (0:ℝ) ≤ 8) lg rad (area e he) (long e he)
    simpa only [B,diagonalWeight,mul_comm (log (2:ℝ))] using d
  have B0 : 0 ≤ B := by
    have w : 0 ≤ HeadTailDiagonal.plateau 45 0.4949 h (0.55*h) := le_max_left _ _
    unfold B
    positivity [w,dyad_pos (b*h/2),G_pos (s:=3/2) (by norm_num),G_pos (s:=1/2) (by norm_num)]
  change _ ≤ mass*B
  calc
    _ ≤ ∑ e∈E,(e:ℝ)^(-(3/2):ℝ)*B := sum_le_sum (fun e he =>
      mul_le_mul_of_nonneg_left (per e he) (rpow_nonneg (Nat.cast_nonneg _) _))
    _ = (∑ e∈E,(e:ℝ)^(-(3/2):ℝ))*B := by rw [sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right massBound B0

theorem diagonal_wheel_sum {n : ℕ} {terminal : ℕ → ℤ} {b : ℝ}
    (height : 1 ≤ logReference n) (b0 : 0 ≤ b) (bhi : b ≤ 1/2) (bgeom : b ≤ 0.467)
    (choices : ∀ q ∈ ordinarySet (reference n), ∃ w > 0, (terminal q,w) ∈ law q)
    (E : Finset ℕ) (T : ℕ → Finset Cell)
    (wheel : ∀ e∈E,3998 ≤ e ∧ e.Coprime 210)
    (included : ∀ e∈E,T e⊆boxesAt n 0 b terminal)
    {r : ℝ} (rad : 0.4949*dyad (height2 n/2) ≤ r) :
    let h := height2 n
    (∑ e∈E,(e:ℝ)^(-(3/2):ℝ)*∑ k∈T e,diagonalWeight r k) ≤
      0.00744*((HeadTailDiagonal.plateau 45 0.4949 h (0.55*h)+1+G (3/2))*
        dyad (b*h/2)*G (1/2)*
        sqrt (8+log 2*((0.55*h+h/2+1)/2-b*h+G (1/2)))) :=
  diagonal_sum_of_mass height b0 bhi bgeom choices E T (wheel_three_halves E wheel) included rad

#print axioms small_live_short_le
#print axioms positive_sum_1230
#print axioms inverse_sum_1230
#print axioms inverse_sum_of_mass
#print axioms diagonal_wheel_sum
#print axioms diagonal_sum_of_mass

end
end OppermannP2.ShiftedFoldStripMoments
