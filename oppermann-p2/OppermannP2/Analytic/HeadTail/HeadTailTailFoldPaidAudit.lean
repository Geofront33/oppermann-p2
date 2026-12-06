import OppermannP2.Analytic.HeadTail.HeadTailTailIdentityAudit
import OppermannP2.Analytic.HeadTail.HeadTailTailFoldAggregateAudit
import OppermannP2.Analytic.HeadTail.HeadTailBudgetPartsAudit

/-! Price the actual nonidentity terms on their occupied quotient axes. -/

namespace OppermannP2.HeadTailTailFoldPaid

open Finset Real HeadTailTailBox HeadTailBoxKernel HeadTailLowFootprint
open TentTailCount (reference cutoff logReference)
open HeadTailActualBox (short_subset)
open ScoreSieveShiftedMass (triangularMean shiftWidth)
open HeadTailAddresses (addressSize)
open ScoreSieveCoprime (dividedAxis quotientBase quotientBase_pos mem_dividedAxis divisor_lt_axis eligible)
open ScoreSievePhysicalAxes (ordinarySet)
open ScoreSieveWordMasks (comparisonCost)
open PrefixCrossedMomentsAudit (dyad)
open HeadTailTailFoldPrice (foldedDensity density_nonneg)
open HeadTailTailFoldAggregate (foldedTailBody nonidentity_fee sum_quotient_prices)
open HeadTailTailIdentity (box_degree)
open LegendreP2.DyadicPrimeMass (Theta4)
open LegendreP2.FullScore (Cell)
open EulerScoreLaw (law)
open private lambda foldFee from OppermannP2.Analytic.HeadTail.HeadTailLowScalarAudit
open scoped Classical

noncomputable section

def nonidentityDivisors (k : Cell) : Finset ℕ := ((range (2*2^k.2+1)).filter eligible).erase 1

def active (n : ℕ) (terminal : ℕ → ℤ) (k : Cell) (e : ℕ) (includeEmpty : Bool := false) : Prop :=
  (dividedAxis (tailRows n terminal k) e).Nonempty ∧
    (dividedAxis (tailCols n terminal k includeEmpty) e).Nonempty

def activeDivisors (n : ℕ) (terminal : ℕ → ℤ) (k : Cell) (includeEmpty : Bool := false) : Finset ℕ :=
  (nonidentityDivisors k).filter (fun e => active n terminal k e includeEmpty)

def foldedContribution (n A B s : ℕ) (terminal : ℕ → ℤ) (k : Cell) {includeEmpty : Bool} (C : Cuts n includeEmpty) : ℝ :=
  ∑ e∈nonidentityDivisors k, (ArithmeticFunction.moebius e:ℝ)*
    ∑ g : Bool×Bool, foldGroup n A B s terminal k C e g

abbrev foldedFee (J : ℝ) := 3.288*(J*(2*J+1))

theorem folded_fee_eq_budget (h J : ℝ) :
    foldedFee J*foldedTailBody h = HeadTailBudgetParts.foldedTail h J := by
  unfold HeadTailBudgetParts.foldedTail foldedTailBody foldedFee foldFee
  ring

private theorem eligible_nonidentity {k : Cell} {e : ℕ} (he : e∈nonidentityDivisors k) : 4001 ≤ e := by
  obtain ⟨ne, inWheel⟩ := mem_erase.mp he
  exact ((mem_filter.mp inWheel).2.resolve_left ne).1

theorem fold_zero {n A B s e : ℕ} {terminal : ℕ → ℤ} {k : Cell} {includeEmpty : Bool} {C : Cuts n includeEmpty}
    (ep : 0 < e) (off : ¬ active n terminal k e includeEmpty) : (∑ g : Bool×Bool, foldGroup n A B s terminal k C e g) = 0 := by
  apply sum_eq_zero
  intro g _
  by_cases short : (dividedAxis (tailRows n terminal k) e).Nonempty
  · have long : dividedAxis (tailCols n terminal k includeEmpty) e = ∅ := not_nonempty_iff_eq_empty.mp fun h => off ⟨short,h⟩
    simp only [foldGroup,grouped_divided ep,long,filter_empty,sum_empty,sum_const_zero]
  · simp only [foldGroup,not_nonempty_iff_eq_empty.mp short,sum_empty]

theorem contribution_eq_active (n A B s : ℕ) (terminal : ℕ → ℤ) (k : Cell) {includeEmpty : Bool} (C : Cuts n includeEmpty) :
    foldedContribution n A B s terminal k C =
      ∑ e∈activeDivisors n terminal k includeEmpty, (ArithmeticFunction.moebius e:ℝ)*
        ∑ g : Bool×Bool, foldGroup n A B s terminal k C e g := by
  unfold foldedContribution activeDivisors
  symm
  apply sum_subset (filter_subset ..)
  intro e he off
  have ep : 0 < e := (by decide : 0 < 4001).trans_le (eligible_nonidentity he)
  rw [fold_zero ep (fun activeE => off (mem_filter.mpr ⟨he,activeE⟩)),mul_zero]

theorem fixed_fold_price {n A B s e : ℕ} {terminal : ℕ → ℤ} {k : Cell} {includeEmpty : Bool}
    (theta : Theta4) (hn : 2 ≤ n) (ha : n^2 ≤ A) (hab : A ≤ B) (hb : B ≤ n^2+2*n) (wide : 2 ≤ B-A)
    (height : 1000 ≤ logReference n) (large : 3 ≤ cutoff n) (xp : 0 < reference n)
    (choices : ∀ p∈ordinarySet (reference n),∃ w>0,(terminal p,w)∈law p)
    (hit : k∈boxes n 0 terminal) (he : e∈nonidentityDivisors k) (C : Cuts n includeEmpty) :
    |(ArithmeticFunction.moebius e:ℝ)* ∑ g : Bool×Bool, foldGroup n A B s terminal k C e g| ≤
      foldedFee (comparisonCost (addressSize n)) *
        quotientPrice n A B e (2^k.1) (2^k.2) (1/quotientBase (2^k.1) e) (foldedDensity n terminal e k.2) := by
  have ep : 0 < e := (by decide : 0 < 4001).trans_le (eligible_nonidentity he)
  have rho0 := density_nonneg n terminal e k.2
  have density : ((dividedAxis (tailRows n terminal k) e).card:ℝ) ≤
      foldedDensity n terminal e k.2 * quotientBase (2^k.2) e := by
    unfold foldedDensity
    have np : 0 < (2:ℕ)^k.2 := by positivity
    have qpos : 0 < (quotientBase (2^k.2) e:ℝ) := Nat.cast_pos.mpr (quotientBase_pos np ep)
    rw [div_mul_cancel₀ _ qpos.ne']
    apply Nat.cast_le.mpr
    apply card_le_card
    intro m hm
    rw [mem_dividedAxis ep] at hm ⊢
    exact short_subset n terminal k ((mem_filter.mp hm).1)
  have energy := HeadTailKernelEnergy.energy_le_quotient (by positivity) ep
    (long_box (terminal:=terminal) (k:=k) (includeEmpty:=includeEmpty) large)
  have raw := quotient_bound (s:=s) theta hn ha hab hb wide height large ep choices C rho0
    (box_degree xp height choices hit) energy density
  have fee := nonidentity_fee e (mem_erase.mp he).1 (HeadTailAddresses.padding height).nonneg
  have price0 := quotientPrice_nonneg n A B e (2^k.1) (2^k.2)
    (1/quotientBase (2^k.1) e) (foldedDensity n terminal e k.2) rho0
  have moebius : |(ArithmeticFunction.moebius e:ℝ)| ≤ 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=e)
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) moebius).trans
    (raw.trans (mul_le_mul_of_nonneg_right fee price0))

/-- Only active quotients incur any price at a fixed shift. -/
theorem fixed_shift_price {n A B s : ℕ} {terminal : ℕ → ℤ} {k : Cell} {includeEmpty : Bool}
    (theta : Theta4) (hn : 2 ≤ n) (ha : n^2 ≤ A) (hab : A ≤ B) (hb : B ≤ n^2+2*n) (wide : 2 ≤ B-A)
    (height : 1000 ≤ logReference n) (large : 3 ≤ cutoff n) (xp : 0 < reference n)
    (choices : ∀ p∈ordinarySet (reference n),∃ w>0,(terminal p,w)∈law p)
    (hit : k∈boxes n 0 terminal) (C : Cuts n includeEmpty) :
    |foldedContribution n A B s terminal k C| ≤
      foldedFee (comparisonCost (addressSize n)) *
        ∑ e∈activeDivisors n terminal k includeEmpty,
          quotientPrice n A B e (2^k.1) (2^k.2) (1/quotientBase (2^k.1) e)
            (foldedDensity n terminal e k.2) := by
  rw [contribution_eq_active n A B s terminal k C,mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum
    (fun e he => fixed_fold_price theta hn ha hab hb wide height large xp choices
      hit (mem_filter.mp he).1 C))

private theorem active_limits {n e : ℕ} {terminal : ℕ → ℤ} {k : Cell} {includeEmpty : Bool}
    (large : 3 ≤ cutoff n) (he : e∈activeDivisors n terminal k includeEmpty) :
    e ≤ 2*2^k.1 ∧ e ≤ 2*2^k.2 := by
  have ep : 0 < e := (by decide : 0 < 4001).trans_le (eligible_nonidentity (mem_filter.mp he).1)
  obtain ⟨short,long⟩ := (mem_filter.mp he).2
  exact ⟨(divisor_lt_axis ep (by positivity) (long_box (includeEmpty:=includeEmpty) large) long).le,
    (divisor_lt_axis ep (by positivity) (short_box large) short).le⟩

/-- The divisor set and its box fibres are independent of the shift. -/
def occupiedDivisors (n : ℕ) (terminal : ℕ → ℤ) (T : Finset Cell) (includeEmpty : Bool := false) :
    Finset ℕ :=
  T.biUnion (fun k => activeDivisors n terminal k includeEmpty)

def foldBoxes (n : ℕ) (terminal : ℕ → ℤ) (T : Finset Cell) (e : ℕ) (includeEmpty : Bool := false) :
    Finset Cell :=
  T.filter (fun k => e∈activeDivisors n terminal k includeEmpty)

private theorem sum_active_comm {n : ℕ} {terminal : ℕ → ℤ} {T : Finset Cell} {includeEmpty : Bool}
    (p : ℕ → Cell → ℝ) :
    (∑ k∈T,∑ e∈activeDivisors n terminal k includeEmpty,p e k) =
      ∑ e∈occupiedDivisors n terminal T includeEmpty,∑ k∈foldBoxes n terminal T e includeEmpty,p e k := by
  let E := occupiedDivisors n terminal T includeEmpty
  let live := fun k => activeDivisors n terminal k includeEmpty
  have restrict (k : Cell) (hk : k∈T) : E.filter (fun e => e∈live k) = live k := by
    ext e
    constructor
    · exact fun h => (mem_filter.mp h).2
    · exact fun h => mem_filter.mpr ⟨mem_biUnion.mpr ⟨k,hk,h⟩,h⟩
  calc
    _ = ∑ k∈T,∑ e∈E,if e∈live k then p e k else 0 := by
      apply sum_congr rfl
      intro k hk
      rw [←sum_filter,restrict k hk]
    _ = ∑ e∈E,∑ k∈T,if e∈live k then p e k else 0 := sum_comm
    _ = _ := by simp only [foldBoxes,sum_filter,live,E]

/-- The actual nonidentity portion of the triangular mean, summed over
occupied boxes, is paid by the folded tail portion of the scalar. -/
theorem folded_on_ray {n A B : ℕ} {terminal : ℕ → ℤ} {includeEmpty : Bool}
    (theta : Theta4) (hn : 2 ≤ n) (ha : n^2 ≤ A) (hab : A ≤ B) (hb : B ≤ n^2+2*n) (wide : 2 ≤ B-A)
    (height : 1000 ≤ logReference n) (large : 3 ≤ cutoff n) (xp : 0 < reference n)
    (choices : ∀ p∈ordinarySet (reference n),∃ w>0,(terminal p,w)∈law p)
    (radius : lambda*dyad (height2 n/2) ≤ (halfRadius (B-A):ℝ))
    (T : Finset Cell) (covered : T⊆boxes n 0 terminal)
    (chart : Cell → ℕ → Cuts n includeEmpty) :
    let W := shiftWidth (logReference n)
    let J := comparisonCost (addressSize n)
    let r : ℝ := halfRadius (B-A)
    (∑ k∈T,|triangularMean W (fun s => foldedContribution n A B s terminal k (chart k s))|) ≤
      (r/logReference n)*HeadTailBudgetParts.foldedTail (height2 n) J := by
  intro W J r
  let E := occupiedDivisors n terminal T includeEmpty
  let F := fun e => foldBoxes n terminal T e includeEmpty
  let price (e : ℕ) (k : Cell) :=
    quotientPrice n A B e (2^k.1) (2^k.2) (1/quotientBase (2^k.1) e) (foldedDensity n terminal e k.2)
  have W0 : 0 < W := by simp [W,shiftWidth]
  have J0 : 0 ≤ J := (HeadTailAddresses.padding height).nonneg
  have live (e : ℕ) (he : e∈E) : 4001 ≤ e := by
    obtain ⟨k,_,he⟩ := mem_biUnion.mp he
    exact eligible_nonidentity (mem_filter.mp he).1
  have inside (e : ℕ) (_ : e∈E) : F e⊆boxes n 0 terminal :=
    (filter_subset ..).trans covered
  have limits (e : ℕ) (_ : e∈E) (k : Cell) (hk : k∈F e) : e ≤ 2*2^k.1 ∧ e ≤ 2*2^k.2 :=
    active_limits large (mem_filter.mp hk).2
  have bound := sum_quotient_prices (A:=A) (B:=B) E F
    (fun e k => foldedDensity n terminal e k.2) xp height choices theta
    live inside limits (fun e _ k _ => density_nonneg n terminal e k.2) (fun _ _ _ _ => le_rfl) radius
  calc
    _ ≤ ∑ k∈T,foldedFee J*(∑ e∈activeDivisors n terminal k includeEmpty,price e k) := by
      apply sum_le_sum
      intro k hk
      exact HeadTailAveragePrice.abs_mean_le W0 (fun a _ b _ =>
        fixed_shift_price theta hn ha hab hb wide height large xp choices (covered hk) (chart k (a+b)))
    _ = foldedFee J * ∑ e∈E,∑ k∈F e,price e k := by
      rw [←mul_sum, sum_active_comm]
    _ ≤ foldedFee J *((r/logReference n)*foldedTailBody (height2 n)) :=
      mul_le_mul_of_nonneg_left bound (by unfold foldedFee; positivity)
    _ = _ := by rw [←folded_fee_eq_budget]; ring

#print axioms fixed_fold_price
#print axioms folded_on_ray

end
end OppermannP2.HeadTailTailFoldPaid
