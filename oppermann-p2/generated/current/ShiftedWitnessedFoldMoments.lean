import ShiftedFoldAggregate
import ShiftedFoldBinMoments
import ShiftedFoldStripMoments
import ShiftedTailTransport

/-! Instantiate the three nonidentity moments on the actual witnessed
Möbius quotients of the shifted tail. -/

namespace OppermannP2.ShiftedWitnessedFoldMoments

open Finset Real TentTailCount
open LegendreP2.FullScore (Cell)
open EulerScoreLaw (law delta)
open ScoreSievePhysicalAxes (ordinarySet)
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
open scoped Classical

noncomputable section

abbrev boundary : ℝ := 0.4444

def divisorsAt (n : ℕ) (b : ℝ) (terminal : ℕ → ℤ) (k : Cell) (includeEmpty : Bool) : Finset ℕ :=
  (((range (2*2^k.2+1)).filter eligible).erase 1).filter fun e =>
    (dividedAxis (tailRowsAt n b terminal k) e).Nonempty ∧
      (dividedAxis (witnessedTailColsAt n b terminal k includeEmpty) e).Nonempty

def densityAt (n : ℕ) (b : ℝ) (terminal : ℕ → ℤ) (e : ℕ) (k : Cell) : ℝ :=
  ((dividedAxis (tailRowsAt n b terminal k) e).card:ℝ)/quotientBase (2^k.2) e

theorem divisor_wheel_at {n e : ℕ} {terminal : ℕ → ℤ} {k : Cell} {includeEmpty : Bool} {b : ℝ}
    (he : e∈divisorsAt n b terminal k includeEmpty) : 4001 ≤ e ∧ e.Coprime 210 := by
  obtain ⟨hne,hm⟩ := mem_erase.mp (mem_filter.mp he).1
  exact (mem_filter.mp hm).2.resolve_left hne

theorem witnessed_long_read_at {n c : ℕ} {terminal : ℕ → ℤ} {k : Cell} {includeEmpty : Bool} {b : ℝ}
    (large : 3 ≤ cutoff n) (hc : c∈witnessedTailColsAt n b terminal k includeEmpty) :
    c∈Ico (2^k.1) (2*2^k.1) ∧ Odd c := by
  have read := long_read_at large (mem_inter.mp hc).1
  exact ⟨read.2.2.1,read.2.2.2.1⟩

theorem density_nonneg_at (n : ℕ) (b : ℝ) (terminal : ℕ → ℤ) (e : ℕ) (k : Cell) :
    0 ≤ densityAt n b terminal e k := by unfold densityAt; positivity

theorem density_le_one_at {n e : ℕ} {terminal : ℕ → ℤ} {b : ℝ} (large : 3 ≤ cutoff n)
    (he : 0 < e) (k : Cell) : densityAt n b terminal e k ≤ 1 := by
  let N : ℕ := 2^k.2
  have box : tailRowsAt n b terminal k ⊆ Ico N (2*N) := fun _ hm =>
    (short_read_at large hm).2.1
  have h := card_le_card (dividedAxis_box he box)
  rw [Nat.card_Ico,show 2*quotientBase N e-quotientBase N e=quotientBase N e by omega] at h
  have qp : (0:ℝ) < quotientBase N e := Nat.cast_pos.mpr (quotientBase_pos (show 0 < N by dsimp [N]; positivity) he)
  exact (div_le_one qp).mpr (by exact_mod_cast h)

theorem live_long_at {n e : ℕ} {terminal : ℕ → ℤ} {k : Cell} {includeEmpty : Bool} {b : ℝ}
    (he : e∈divisorsAt n b terminal k includeEmpty) :
    (dividedAxis (longCoordinatesAt n b terminal k) e).Nonempty := by
  have ep := (by decide : 0 < 4001).trans_le (divisor_wheel_at he).1
  obtain ⟨q,hq⟩ := (mem_filter.mp he).2.2
  have col := (mem_dividedAxis ep).mp hq
  exact ⟨q,(mem_dividedAxis ep).mpr ((mem_filter.mp (mem_inter.mp col).1).1)⟩

theorem divisor_limits_at {n e : ℕ} {terminal : ℕ → ℤ} {k : Cell} {includeEmpty : Bool} {b : ℝ}
    (large : 3 ≤ cutoff n) (he : e∈divisorsAt n b terminal k includeEmpty) :
    e ≤ 2*2^k.1 ∧ e ≤ 2*2^k.2 := by
  have ep := (by decide : 0 < 4001).trans_le (divisor_wheel_at he).1
  obtain ⟨rowLive,col⟩ := (mem_filter.mp he).2
  exact ⟨(divisor_lt_axis ep (by positivity) (fun _ h => (witnessed_long_read_at large h).1) col).le,
    (divisor_lt_axis ep (by positivity) (fun _ h => (short_read_at large h).2.1) rowLive).le⟩

def divisors (n : ℕ) (terminal : ℕ → ℤ) (k : Cell) (includeEmpty : Bool) : Finset ℕ :=
  divisorsAt n boundary terminal k includeEmpty

def density (n : ℕ) (terminal : ℕ → ℤ) (e : ℕ) (k : Cell) : ℝ :=
  densityAt n boundary terminal e k

theorem divisor_wheel {n e : ℕ} {terminal : ℕ → ℤ} {k : Cell} {includeEmpty : Bool}
    (he : e∈divisors n terminal k includeEmpty) : 4001 ≤ e ∧ e.Coprime 210 :=
  divisor_wheel_at he

private theorem witnessed_long_read {n c : ℕ} {terminal : ℕ → ℤ} {k : Cell} {includeEmpty : Bool}
    (large : 3 ≤ cutoff n) (hc : c∈witnessedTailColsAt n boundary terminal k includeEmpty) :
    c∈Ico (2^k.1) (2*2^k.1) ∧ Odd c :=
  witnessed_long_read_at large hc

theorem density_nonneg (n : ℕ) (terminal : ℕ → ℤ) (e : ℕ) (k : Cell) :
    0 ≤ density n terminal e k :=
  density_nonneg_at n boundary terminal e k

theorem density_le_one {n e : ℕ} {terminal : ℕ → ℤ} (large : 3 ≤ cutoff n)
    (he : 0 < e) (k : Cell) : density n terminal e k ≤ 1 :=
  density_le_one_at large he k

private theorem live_long {n e : ℕ} {terminal : ℕ → ℤ} {k : Cell} {includeEmpty : Bool}
    (he : e∈divisors n terminal k includeEmpty) :
    (dividedAxis (longCoordinatesAt n boundary terminal k) e).Nonempty :=
  live_long_at he

theorem divisor_limits {n e : ℕ} {terminal : ℕ → ℤ} {k : Cell} {includeEmpty : Bool}
    (large : 3 ≤ cutoff n) (he : e∈divisors n terminal k includeEmpty) :
    e ≤ 2*2^k.1 ∧ e ≤ 2*2^k.2 :=
  divisor_limits_at large he

private theorem sum_divisor_comm (T : Finset Cell) (E : Cell → Finset ℕ) (f : Cell → ℕ → ℝ) :
    (∑ k∈T,∑ e∈E k,f k e) = ∑ e∈T.biUnion E,∑ k∈T.filter (fun k => e∈E k),f k e := by
  have restrict (k : Cell) (hk : k∈T) : (T.biUnion E).filter (fun e => e∈E k) = E k := by
    ext e
    exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_biUnion.mpr ⟨k,hk,h⟩,h⟩⟩
  calc
    _ = ∑ k∈T,∑ e∈T.biUnion E,if e∈E k then f k e else 0 := by
      apply sum_congr rfl
      intro k hk
      rw [←sum_filter,restrict k hk]
    _ = ∑ e∈T.biUnion E,∑ k∈T,if e∈E k then f k e else 0 := sum_comm
    _ = _ := by simp only [sum_filter]

def diagonalCapOfMass (h mass : ℝ) : ℝ :=
  mass*((HeadTailDiagonal.plateau 45 0.4949 h (0.55*h)+1+G (3/2))*
    dyad (boundary*h/2)*G (1/2)*
    sqrt (8+log 2*((0.55*h+h/2+1)/2-boundary*h+G (1/2))))

def positiveCapOfMass (h mass : ℝ) : ℝ :=
  dyad (0.275*h)*G (1/2)*(mass*G (1/2)*dyad (0.062*h)+
    (3*exp (delta/2))*dyad (0.0528*h)*(0.0344*h+1))

def inverseCapOfMass (n : ℕ) (mass : ℝ) : ℝ :=
  let h := height2 n
  (dyad (0.7271*h)*G (5/4)*G (1/4))*
    (mass*dyad (-0.005625*h)+2*exp (-(5/4:ℝ)*ShiftedFoldStripMoments.edge1230 n))

abbrev diagonalCap (h : ℝ) : ℝ := diagonalCapOfMass h 0.00744
abbrev positiveCap (h : ℝ) : ℝ := positiveCapOfMass h 0.00744
abbrev inverseCap (n : ℕ) : ℝ := inverseCapOfMass n 0.000026

def bodyOfMass (n : ℕ) (mass32 mass94 : ℝ) : ℝ :=
  let h := height2 n
  (3.464102*diagonalMultiplier h*dyad (-h/4))*diagonalCapOfMass h mass32+
    (10.392306*positiveMultiplier h*dyad (-3*h/8))*positiveCapOfMass h mass32+
    (41.03246*inverseMultiplier h*dyad (-3*h/4))*inverseCapOfMass n mass94

def body (n : ℕ) : ℝ :=
  let h := height2 n
  (3.464102*diagonalMultiplier h*dyad (-h/4))*diagonalCap h+
    (10.392306*positiveMultiplier h*dyad (-3*h/8))*positiveCap h+
    (41.03246*inverseMultiplier h*dyad (-3*h/4))*inverseCap n

/-- Aggregate the price of any retained family of witnessed quotients. -/
theorem sum_witnessed_prices_of_mass {n A B : ℕ} {terminal : ℕ → ℤ} {includeEmpty : Bool}
    {mass32 mass94 : ℝ}
    (xp : 0 < reference n) (height : 220 ≤ logReference n) (large : 3 ≤ cutoff n)
    (choices : ∀ q ∈ ordinarySet (reference n), ∃ w > 0, (terminal q,w) ∈ law q)
    (T : Finset Cell) (covered : T⊆boxesAt n 0 boundary terminal)
    (E : Cell → Finset ℕ) (support : ∀ k∈T,E k ⊆ divisors n terminal k includeEmpty)
    (massNonneg : 0 ≤ mass32)
    (bound32 : (∑ e∈T.biUnion E, (e:ℝ)^(-(3/2):ℝ)) ≤ mass32)
    (bound94 : (∑ e∈T.biUnion E, (e:ℝ)^(-(9/4):ℝ)) ≤ mass94)
    (radius : 0.4949*dyad (height2 n/2) ≤ (halfRadius (B-A):ℝ)) :
    (∑ k∈T,∑ e∈E k,quotientPrice n A B e (2^k.1) (2^k.2)
      (1/quotientBase (2^k.1) e) (density n terminal e k)) ≤
      ((halfRadius (B-A):ℝ)/logReference n)*bodyOfMass n mass32 mass94 := by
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
  have L0 : 0 < L := (by norm_num : (0:ℝ) < 220).trans_le height
  have s0 : 0 ≤ r/L := div_nonneg (Nat.cast_nonneg _) L0.le
  have d0 : 0 ≤ d := by unfold d diagonalMultiplier; rw [height2_log]; positivity [dyad_pos (-h/4),L0]
  have p0 : 0 ≤ p := by unfold p positiveMultiplier; rw [height2_log]; positivity [dyad_pos (-3*h/8),L0]
  have u0 : 0 ≤ u := by unfold u inverseMultiplier; rw [height2_log]; positivity [dyad_pos (-3*h/4),L0]
  have entry (k : Cell) (hk : k∈T) (e : ℕ) (he : e∈E k) :
      quotientPrice n A B e (2^k.1) (2^k.2) (1/quotientBase (2^k.1) e) (density n terminal e k) ≤
        (r/L)*(d*D e k+p*P e k+u*I e k) := by
    have ep := (by decide : 0 < 4001).trans_le (divisor_wheel (support k hk he)).1
    have lim := divisor_limits large (support k hk he)
    exact point_price k xp (le_trans (by norm_num) height) (height2_log n).symm
      (density_nonneg n terminal e k) ep lim.1 lim.2 radius
  have wheelF (e : ℕ) (he : e∈F) : 4001 ≤ e ∧ e.Coprime 210 := by
    obtain ⟨k,hk,div⟩ := mem_biUnion.mp he
    exact divisor_wheel (support k hk div)
  have included (e : ℕ) (_he : e∈F) : boxes e ⊆ boxesAt n 0 boundary terminal :=
    (filter_subset _ _).trans covered
  have wheelA (k : Cell) (hk : k∈T) (e : ℕ) (he : e∈E k) : 3998 ≤ e :=
    (by decide : 3998 ≤ 4001).trans (divisor_wheel (support k hk he)).1
  have uunit (k : Cell) (hk : k∈T) (e : ℕ) (he : e∈E k) : density n terminal e k ≤ 1 :=
    density_le_one large ((by decide : 0 < 4001).trans_le (divisor_wheel (support k hk he)).1) k
  have dsum : (∑ k∈T,∑ e∈E k,D e k) ≤ diagonalCapOfMass h mass32 := by
    rw [sum_divisor_comm]
    change (∑ e∈F,∑ k∈boxes e,D e k) ≤ _
    simp only [D,←mul_sum]
    exact ShiftedFoldStripMoments.diagonal_sum_of_mass (le_trans (by norm_num) height)
      (by norm_num [boundary]) (by norm_num [boundary]) (by norm_num [boundary])
      choices F boxes bound32 included radius
  have psum : (∑ k∈T,∑ e∈E k,P e k) ≤ positiveCapOfMass h mass32 := by
    apply ShiftedFoldBinMoments.positive_sum_by_bins_of_mass height choices T E covered wheelA
      (fun k hk _ he => live_long (support k hk he)) uunit massNonneg
    intro k hk
    exact (sum_le_sum_of_subset_of_nonneg (fun e he => mem_biUnion.mpr ⟨k,hk,he⟩)
      (fun _ _ _ => by positivity)).trans bound32
  have isum : (∑ k∈T,∑ e∈E k,I e k) ≤ inverseCapOfMass n mass94 := by
    rw [sum_divisor_comm]
    change (∑ e∈F,∑ k∈boxes e,I e k) ≤ _
    simp only [I,inverseMoment,←mul_sum,show (1.5:ℝ)=3/2 by norm_num]
    exact ShiftedFoldStripMoments.inverse_sum_of_mass (le_trans (by norm_num) height)
      choices F boxes (fun e he => (wheelF e he).1) included
      (fun _ _ k hk => live_long (support k (mem_filter.mp hk).1 (mem_filter.mp hk).2))
      (fun e _ k hk => uunit k (mem_filter.mp hk).1 e (mem_filter.mp hk).2) bound94
  refine (sum_le_sum (fun k hk => sum_le_sum (entry k hk))).trans ?_
  simp only [sum_add_distrib,←mul_sum]
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left dsum d0) (mul_le_mul_of_nonneg_left psum p0))
    (mul_le_mul_of_nonneg_left isum u0)) s0

theorem sum_witnessed_prices {n A B : ℕ} {terminal : ℕ → ℤ} {includeEmpty : Bool}
    (xp : 0 < reference n) (height : 220 ≤ logReference n) (large : 3 ≤ cutoff n)
    (choices : ∀ q ∈ ordinarySet (reference n), ∃ w > 0, (terminal q,w) ∈ law q)
    (T : Finset Cell) (covered : T⊆boxesAt n 0 boundary terminal)
    (radius : 0.4949*dyad (height2 n/2) ≤ (halfRadius (B-A):ℝ)) :
    (∑ k∈T,∑ e∈divisors n terminal k includeEmpty,quotientPrice n A B e (2^k.1) (2^k.2)
      (1/quotientBase (2^k.1) e) (density n terminal e k)) ≤
      ((halfRadius (B-A):ℝ)/logReference n)*body n := by
  let E := fun k => divisors n terminal k includeEmpty
  have wheel (e : ℕ) (he : e∈T.biUnion E) : 4001 ≤ e ∧ e.Coprime 210 := by
    obtain ⟨_,_,div⟩ := mem_biUnion.mp he
    exact divisor_wheel div
  exact sum_witnessed_prices_of_mass xp height large choices T covered E (fun _ _ => Subset.refl _)
    (by norm_num) (ScoreSieveDyadicBudget.wheel_three_halves _ (fun e he =>
      ⟨(by decide : 3998 ≤ 4001).trans (wheel e he).1, (wheel e he).2⟩))
    (ShiftedFoldMoments.low_fold_inverse_mass _ (fun e he => (wheel e he).1)) radius

#print axioms sum_witnessed_prices
#print axioms sum_witnessed_prices_of_mass

end
end OppermannP2.ShiftedWitnessedFoldMoments
