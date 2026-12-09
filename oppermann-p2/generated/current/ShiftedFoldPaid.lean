import ShiftedFoldAggregate
import ShiftedIdentityGroup
import Batteries.Tactic.OpenPrivate

/-! The actual nonidentity terms, priced only on occupied quotients.
Their shifted average uses the same packet/column transport. -/
namespace OppermannP2.ShiftedFoldPaid

open Finset Real ShiftedTailTransport ShiftedFoldTensor
open TentTailCount (reference cutoff logReference)
open ShiftedActualProjection (short_subset)
open ScoreSieveShiftedMass (triangularMean shiftWidth mean_const mean_mono)
open HeadTailAddresses (addressSize)
open HeadTailBoxKernel (tailFee)
open HeadTailDisjointAudit (modeWeight)
open ScoreSieveCoprime (dividedAxis quotientBase quotientBase_pos mem_dividedAxis divisor_lt_axis eligible)
open ScoreSievePhysicalAxes (ordinarySet)
open ScoreSieveWordMasks (comparisonCost)
open PrefixCrossedMomentsAudit (dyad)
open ShiftedFoldMoments (foldedDensity density_nonneg)
open ShiftedFoldAggregate (foldedTailBody nonidentity_fee sum_quotient_prices)
open TailHeight (height2)
open OccupiedSupport (boxes)
open LegendreP2.DyadicPrimeMass (Theta4)
open LegendreP2.FullScore (Cell)
open EulerScoreLaw (law)
open private box_degree from ShiftedIdentityGroup
open private group_member from ShiftedTailTransport
open scoped Classical

noncomputable section

private theorem abs_mean_le {W : ℕ} {f : ℕ → ℝ} {price : ℝ} (W0 : 0 < W)
    (uniform : ∀ u < W, ∀ v < W, |f (u+v)| ≤ price) :
    |triangularMean W f| ≤ price := by
  refine abs_le.mpr ⟨?_,?_⟩
  · rw [←mean_const W0 (-price)]
    exact mean_mono (fun u hu v hv => (abs_le.mp (uniform u hu v hv)).1)
  · rw [←mean_const W0 price]
    exact mean_mono (fun u hu v hv => (abs_le.mp (uniform u hu v hv)).2)

/-- Actual reciprocal energy of a fixed long quotient axis. -/
def reciprocalEnergy (I : Finset ℕ) : ℝ := ∑ c ∈ I, 1/(c:ℝ)^2

private theorem reciprocalEnergy_nonneg (I : Finset ℕ) : 0 ≤ reciprocalEnergy I :=
  sum_nonneg fun _ _ => by positivity

private theorem fee_nonneg {n e : ℕ} (height : 968 ≤ logReference n) :
    0 ≤ tailFee e (comparisonCost (addressSize n)) := by
  have J0 := (ShiftedAddresses.padding height).nonneg
  unfold tailFee
  split <;> positivity

/-- Collect the four disjoint long-column energies before paying the
tail-mask price. The same statement holds at the identity divisor and
at every nonidentity fold. -/
theorem quotient_bound {n A B s e : ℕ} {terminal : ℕ → ℤ} {k : Cell}
    {includeEmpty : Bool}
    (theta : LegendreP2.DyadicPrimeMass.Theta4)
    (hn : 2 ≤ n) (ha : n^2 ≤ A) (hab : A ≤ B) (hb : B ≤ n^2+2*n) (wide : 2 ≤ B-A)
    (height : 968 ≤ logReference n) (large : 3 ≤ cutoff n) (ep : 0 < e)
    (choices : ∀ p ∈ ordinarySet (reference n), ∃ w > 0, (terminal p,w) ∈ law p)
    (C : Cuts n includeEmpty) {E rho : ℝ} (rho0 : 0 ≤ rho)
    (degree : log ((2^k.1:ℕ):ℝ)+log ((2^k.2:ℕ):ℝ) ≤ (11/20:ℝ)*logReference n)
    (energy : reciprocalEnergy (dividedAxis (tailCols n terminal k includeEmpty) e) ≤ E)
    (density : ((dividedAxis (tailRows n terminal k) e).card:ℝ) ≤ rho*quotientBase (2^k.2) e) :
    |∑ g : Bool×Bool, foldGroup n A B s terminal k C e g| ≤
      1.644 * tailFee e (comparisonCost (addressSize n)) *
        quotientPrice n A B e (2^k.1) (2^k.2) E rho := by
  let Egroup (g : Bool×Bool) := reciprocalEnergy (dividedAxis (groupedCols n terminal k g includeEmpty) e)
  let J := tailFee e (comparisonCost (addressSize n))
  let M : ℕ := 2^k.1
  let N : ℕ := 2^k.2
  let price := quotientPrice n A B e M N 1 rho
  have E0 := (reciprocalEnergy_nonneg _).trans energy
  have price0 : 0 ≤ price := quotientPrice_nonneg n A B e M N 1 rho rho0
  have J0 : 0 ≤ J := fee_nonneg height
  have longSub (g : Bool×Bool) : groupedCols n terminal k g includeEmpty ⊆ tailCols n terminal k includeEmpty :=
    fun _ h => (mem_filter.mp h).1
  have estimates (g : Bool×Bool) :
      |foldGroup n A B s terminal k C e g| ≤
        modeWeight g.1 * (J * quotientPrice n A B e M N (Egroup g) rho) := by
    have raw := quotient_discrepancy (e:=e) (M:=M) (N:=N) hn ha hab hb wide (le_trans (by norm_num) height) ep
      (by dsimp [M]; positivity) (by dsimp [N]; positivity)
      (groupedCols n terminal k g includeEmpty) (tailRows n terminal k)
      ((longSub g).trans (long_box large)) (short_box large)
      (fun x hx => long_odd large x (longSub g hx)) (short_odd large)
      degree (le_refl (Egroup g)) density rho0
    exact group_bound theta height large ep choices C g (quotientPrice_nonneg n A B e M N _ rho rho0) raw
  have distinct := HeadTailDisjointAudit.grouped_reciprocal_norm
    (dividedAxis (tailCols n terminal k includeEmpty) e) (fun g => dividedAxis (groupedCols n terminal k g includeEmpty) e)
    (fun z => label n (e*z)) (scale:=1) zero_le_one
    (fun g z hz => by
      obtain ⟨inside,same⟩ := group_member ep hz
      exact ⟨(mem_dividedAxis ep).mpr inside,same⟩)
  have combined : (∑ g : Bool×Bool, modeWeight g.1*sqrt (Egroup g)) ≤ 1.644*sqrt E := by
    exact (by simpa only [Egroup,reciprocalEnergy,one_mul] using distinct : _ ≤
      1.644*sqrt (reciprocalEnergy (dividedAxis (tailCols n terminal k includeEmpty) e))).trans
      (mul_le_mul_of_nonneg_left (sqrt_le_sqrt energy) (by norm_num))
  calc
    _ ≤ ∑ g : Bool×Bool, |foldGroup n A B s terminal k C e g| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ g : Bool×Bool, modeWeight g.1 * (J * quotientPrice n A B e M N (Egroup g) rho) :=
      sum_le_sum fun g _ => estimates g
    _ = (J*price) * ∑ g : Bool×Bool, modeWeight g.1*sqrt (Egroup g) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro g _
      rw [ShiftedFoldTensor.quotient_energy n A B e M N rho (reciprocalEnergy_nonneg _)]
      dsimp only [price]
      ring
    _ ≤ (J*price)*(1.644*sqrt E) := mul_le_mul_of_nonneg_left combined (mul_nonneg J0 price0)
    _ = _ := by
      rw [ShiftedFoldTensor.quotient_energy n A B e M N rho E0]
      dsimp only [J,price,M,N]
      ring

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
    (height : 968 ≤ logReference n) (large : 3 ≤ cutoff n) (_xp : 0 < reference n)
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
    (box_degree (le_trans (by norm_num) height) choices hit) energy density
  have fee := nonidentity_fee e (mem_erase.mp he).1 (ShiftedAddresses.padding height).nonneg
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
    (height : 968 ≤ logReference n) (large : 3 ≤ cutoff n) (xp : 0 < reference n)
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
    (height : 968 ≤ logReference n) (large : 3 ≤ cutoff n) (xp : 0 < reference n)
    (choices : ∀ p∈ordinarySet (reference n),∃ w>0,(terminal p,w)∈law p)
    (radius : (0.4949:ℝ)*dyad (height2 n/2) ≤ (halfRadius (B-A):ℝ))
    (T : Finset Cell) (covered : T⊆boxes n 0 terminal)
    (chart : Cell → ℕ → Cuts n includeEmpty) :
    let W := shiftWidth (logReference n)
    let J := comparisonCost (addressSize n)
    let r : ℝ := halfRadius (B-A)
    (∑ k∈T,|triangularMean W (fun s => foldedContribution n A B s terminal k (chart k s))|) ≤
      (r/logReference n)*(foldedFee J*foldedTailBody (height2 n)) := by
  intro W J r
  let E := occupiedDivisors n terminal T includeEmpty
  let F := fun e => foldBoxes n terminal T e includeEmpty
  let price (e : ℕ) (k : Cell) :=
    quotientPrice n A B e (2^k.1) (2^k.2) (1/quotientBase (2^k.1) e) (foldedDensity n terminal e k.2)
  have W0 : 0 < W := by simp [W,shiftWidth]
  have J0 : 0 ≤ J := (ShiftedAddresses.padding height).nonneg
  have live (e : ℕ) (he : e∈E) : 4001 ≤ e := by
    obtain ⟨k,_,he⟩ := mem_biUnion.mp he
    exact eligible_nonidentity (mem_filter.mp he).1
  have inside (e : ℕ) (_ : e∈E) : F e⊆boxes n 0 terminal :=
    (filter_subset ..).trans covered
  have limits (e : ℕ) (_ : e∈E) (k : Cell) (hk : k∈F e) : e ≤ 2*2^k.1 ∧ e ≤ 2*2^k.2 :=
    active_limits large (mem_filter.mp hk).2
  have bound := sum_quotient_prices (A:=A) (B:=B) E F
    (fun e k => foldedDensity n terminal e k.2) xp (le_trans (by norm_num) height) choices theta
    live inside limits (fun e _ k _ => density_nonneg n terminal e k.2) (fun _ _ _ _ => le_rfl) radius
  calc
    _ ≤ ∑ k∈T,foldedFee J*(∑ e∈activeDivisors n terminal k includeEmpty,price e k) := by
      apply sum_le_sum
      intro k hk
      exact abs_mean_le W0 (fun a _ b _ =>
        fixed_shift_price theta hn ha hab hb wide height large xp choices (covered hk) (chart k (a+b)))
    _ = foldedFee J * ∑ e∈E,∑ k∈F e,price e k := by
      rw [←mul_sum, sum_active_comm]
    _ ≤ foldedFee J *((r/logReference n)*foldedTailBody (height2 n)) :=
      mul_le_mul_of_nonneg_left bound (by unfold foldedFee; positivity)
    _ = _ := by ring

#print axioms fixed_fold_price
#print axioms folded_on_ray

end
end OppermannP2.ShiftedFoldPaid
