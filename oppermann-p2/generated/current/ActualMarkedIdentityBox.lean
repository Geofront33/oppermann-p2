import WeightedOddEnergyTensor
import ShiftedTailTransport
import Batteries.Tactic.OpenPrivate

namespace OppermannP2.ActualMarkedIdentityBox

open Finset Real LegendreP2.Comparison
open TentTailCount (reference logReference cutoff)
open LegendreP2.FullScore (Cell)
open EulerScoreLaw (law)
open ScoreSievePhysicalAxes (ordinarySet)
open ScoreSieveCoprime (dividedAxis mem_dividedAxis)
open ScoreSieveWordMasks (comparisonCost)
open HeadTailBoxKernel (tailFee)
open ShiftedIdentityTensor (weightedEnergyPrice)
open ShiftedTailTransport (Cuts foldGroupOn guardedColumnAt label tailRowsAt tailColsAt witnessedTailColsAt)
open ShiftedTailTransport (IdentityWindows groupComparisonFee group_bound_guarded_on group_bound_guarded_local)
open private short_read_at long_read_at from ShiftedTailTransport

noncomputable section

def guardedEnergy (n : ℕ) (boundary : ℝ) (I : Finset ℕ) : ℝ :=
  ∑ m ∈ I, ‖guardedColumnAt n boundary m/(m:ℂ)‖^2

def witnessedGroup (n : ℕ) (boundary : ℝ) (terminal : ℕ → ℤ) (k : Cell) (includeEmpty : Bool)
    (g : Bool×Bool) : Finset ℕ :=
  (witnessedTailColsAt n boundary terminal k includeEmpty).filter fun c => label n c=g

theorem witnessed_mode_energy (n : ℕ) (boundary : ℝ) (terminal : ℕ → ℤ) (k : Cell)
    (includeEmpty mode : Bool) :
    guardedEnergy n boundary (witnessedGroup n boundary terminal k includeEmpty (mode,false))+
      guardedEnergy n boundary (witnessedGroup n boundary terminal k includeEmpty (mode,true)) =
      guardedEnergy n boundary
        ((witnessedTailColsAt n boundary terminal k includeEmpty).filter fun c => (label n c).1=mode) := by
  let W := (witnessedTailColsAt n boundary terminal k includeEmpty).filter fun c => (label n c).1=mode
  have left : witnessedGroup n boundary terminal k includeEmpty (mode,false) =
      W.filter fun c => (label n c).2=false := by
    ext c
    simp only [witnessedGroup,W,mem_filter,Prod.ext_iff]
    tauto
  have right : witnessedGroup n boundary terminal k includeEmpty (mode,true) =
      W.filter fun c => ¬(label n c).2=false := by
    ext c
    simp only [witnessedGroup,W,mem_filter,Prod.ext_iff,Bool.not_eq_false]
    tauto
  rw [left,right]
  exact sum_filter_add_sum_filter_not W (fun c => (label n c).2=false) _

theorem witnessed_group_sum {n A B s e : ℕ} {terminal : ℕ → ℤ} {k : Cell}
    {includeEmpty : Bool} {boundary : ℝ} (C : Cuts n includeEmpty) (ep : 0 < e) :
    foldGroupOn n A B s boundary terminal C e (tailRowsAt n boundary terminal k)
      (witnessedTailColsAt n boundary terminal k includeEmpty) =
      ∑ g : Bool×Bool, foldGroupOn n A B s boundary terminal C e (tailRowsAt n boundary terminal k)
        (witnessedGroup n boundary terminal k includeEmpty g) := by
  let rows := tailRowsAt n boundary terminal k
  let cols := witnessedTailColsAt n boundary terminal k includeEmpty
  have groups (g : Bool×Bool) :
      dividedAxis (witnessedGroup n boundary terminal k includeEmpty g) e =
        (dividedAxis cols e).filter fun b => label n (e*b)=g := by
    ext b
    simp only [witnessedGroup,cols,mem_dividedAxis ep,mem_filter]
  simp only [foldGroupOn]
  rw [sum_comm (s := (univ : Finset (Bool×Bool))) (t := dividedAxis rows e)]
  apply sum_congr rfl
  intro a _
  simp_rw [groups]
  exact (sum_fiberwise_of_maps_to (fun b _ => mem_univ (label n (e*b)))
    (fun b => ShiftedTailTransport.payoffAt n A B s boundary terminal C (e*a) (e*b))).symm

theorem guardedEnergy_le (n : ℕ) (boundary : ℝ) (I : Finset ℕ) :
    guardedEnergy n boundary I ≤
      ∑ m ∈ I,(|ScoreSievePhysicalAxes.markCoefficient (reference n)
        (ScoreSievePhysicalPackets.mark n m)|/(m:ℝ))^2 := by
  unfold guardedEnergy
  apply sum_le_sum
  intro m _
  rw [norm_div,Complex.norm_natCast]
  exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right
    (ShiftedTailTransport.guardedColumn_norm_le n boundary m) (Nat.cast_nonneg _)) 2

private theorem two_root_sum {a b : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b) :
    sqrt a+sqrt b ≤ sqrt 2*sqrt (a+b) := by
  have aa := sq_sqrt a0
  have bb := sq_sqrt b0
  have cc := sq_sqrt (add_nonneg a0 b0)
  have dd := sq_sqrt (by norm_num : (0:ℝ)≤2)
  have t : (sqrt 2*sqrt (a+b))^2=2*(a+b) := by rw [mul_pow,cc,dd]
  have le : (sqrt a+sqrt b)^2≤(sqrt 2*sqrt (a+b))^2 := by
    nlinarith only [aa,bb,t,sq_nonneg (sqrt a-sqrt b)]
  exact le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity) le

/-- Only the two suffix parities use Cauchy. The mark weights are
already inside the energy for each group. -/
theorem parity_group_norm (E : Bool×Bool → ℝ) (E0 : ∀ g, 0 ≤ E g) :
    (∑ g : Bool×Bool,sqrt (E g)) ≤ sqrt 2*(
      sqrt (E (false,false)+E (false,true))+sqrt (E (true,false)+E (true,true))) := by
  have a := two_root_sum (E0 (false,false)) (E0 (false,true))
  have b := two_root_sum (E0 (true,false)) (E0 (true,true))
  have expand : (∑ g : Bool×Bool,sqrt (E g)) =
      (sqrt (E (false,false))+sqrt (E (false,true)))+
        (sqrt (E (true,false))+sqrt (E (true,true))) := by
    rw [←Finset.univ_product_univ,sum_product]
    have bools : (univ : Finset Bool) = {false,true} := by decide
    simp [bools]
    ring
  rw [expand,mul_add]
  exact add_le_add a b

set_option maxHeartbeats 600000 in
/-- A labelled physical subfamily can be priced using the actual guarded
long coefficient before any comparison test is expanded. -/
theorem box_bound_with_windows {n A B s : ℕ} {boundary rho E : ℝ} {terminal : ℕ → ℤ} {k : Cell}
    {includeEmpty : Bool} {rows cols : Finset ℕ}
    (theta : LegendreP2.DyadicPrimeMass.Theta4) (height : 846 ≤ logReference n)
    (large : 3 ≤ cutoff n) (hn : 2 ≤ n) (ha : n^2 ≤ A) (hab : A ≤ B) (hb : B ≤ n^2+2*n)
    (wide : 2 ≤ B-A) (li : 0 < k.1) (si : 4 ≤ k.2)
    (choices : ∀ p ∈ ordinarySet (reference n), ∃ w > 0, (terminal p,w) ∈ law p)
    (degree : log ((2^k.1:ℕ):ℝ)+log ((2^k.2:ℕ):ℝ) ≤ (11/20:ℝ)*logReference n)
    (recip : guardedEnergy n boundary cols ≤ E)
    (density : (rows.card:ℝ) ≤ rho*(2^k.2:ℕ)) (rho0 : 0 ≤ rho)
    (C : Cuts n includeEmpty) (g : Bool×Bool)
    (rowsSub : rows ⊆ tailRowsAt n boundary terminal k)
    (colsSub : cols ⊆ tailColsAt n boundary terminal k includeEmpty)
    (labels : ∀ c ∈ cols, label n c = g) (windows : Option IdentityWindows)
    (covered : ∀ W, windows = some W → W.Covers n terminal g.2 rows) :
    |foldGroupOn n A B s boundary terminal C 1 rows cols| ≤
      groupComparisonFee n 1 windows*
        weightedEnergyPrice (2^(k.1-1)) (2^k.2) (reference n) (halfRadius (B-A):ℝ) rho E := by
  let P : ℕ := 2^(k.1-1)
  let N : ℕ := 2^k.2
  have peq : 2*P=2^k.1 := by
    have e : k.1-1+1=k.1 := by omega
    calc
      _ = (2:ℕ)^(k.1-1+1) := by unfold P; rw [pow_succ,mul_comm]
      _ = _ := congrArg (fun t : ℕ => (2:ℕ)^t) e
  have np : 16 ≤ N := pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) si
  have ev : Even N := by
    refine ⟨2^(k.2-1),?_⟩
    have e : k.2-1+1=k.2 := by omega
    calc
      N = (2:ℕ)^(k.2-1+1) := congrArg (fun t : ℕ => (2:ℕ)^t) e.symm
      _ = _ := by rw [pow_succ]; ring
  have sb : rows ⊆ Ico N (2*N) :=
    fun _ hm => (short_read_at large (rowsSub hm)).2.1
  have lb : cols ⊆ Ico (2*P) (2*(2*P)) := by
    rw [peq]
    exact fun _ hm => (long_read_at large (colsSub hm)).2.2.1
  have so : ∀ m ∈ rows, Odd m :=
    fun _ hm => (short_read_at large (rowsSub hm)).2.2.1
  have lo : ∀ m ∈ cols, Odd m :=
    fun _ hm => (long_read_at large (colsSub hm)).2.2.2.1
  have deg : log ((2*P:ℕ):ℝ)+log (N:ℝ) ≤ (11/20:ℝ)*logReference n := by
    rw [peq]
    exact degree
  have log_ok : 8 ≤ logReference n := by linarith only [height]
  have raw := WeightedOddEnergyTensor.tensor_energy (P:=P) (N:=N) (E:=E) hn ha hab hb wide log_ok
    (show 0 < P by positivity) np ev cols rows (guardedColumnAt n boundary) lb sb lo so deg
    recip density rho0
  have price0 := WeightedOddEnergyTensor.price_nonneg P N
    (r0:=Nat.cast_nonneg (halfRadius (B-A))) (X:=reference n) (E:=E) rho0
  cases windows with
  | none =>
    exact group_bound_guarded_on (e:=1) theta height large (by decide) choices C g rowsSub colsSub labels
      price0 (by simpa only [one_mul] using raw)
  | some W =>
    exact group_bound_guarded_local (e:=1) theta height large (by decide) choices C g rowsSub colsSub labels
      price0 W (covered W rfl) (by simpa only [one_mul] using raw)

theorem box_bound {n A B s : ℕ} {boundary rho E : ℝ} {terminal : ℕ → ℤ} {k : Cell}
    {includeEmpty : Bool} {rows cols : Finset ℕ}
    (theta : LegendreP2.DyadicPrimeMass.Theta4) (height : 846 ≤ logReference n)
    (large : 3 ≤ cutoff n) (hn : 2 ≤ n) (ha : n^2 ≤ A) (hab : A ≤ B) (hb : B ≤ n^2+2*n)
    (wide : 2 ≤ B-A) (li : 0 < k.1) (si : 4 ≤ k.2)
    (choices : ∀ p ∈ ordinarySet (reference n), ∃ w > 0, (terminal p,w) ∈ law p)
    (degree : log ((2^k.1:ℕ):ℝ)+log ((2^k.2:ℕ):ℝ) ≤ (11/20:ℝ)*logReference n)
    (recip : guardedEnergy n boundary cols ≤ E)
    (density : (rows.card:ℝ) ≤ rho*(2^k.2:ℕ)) (rho0 : 0 ≤ rho)
    (C : Cuts n includeEmpty) (g : Bool×Bool)
    (rowsSub : rows ⊆ tailRowsAt n boundary terminal k)
    (colsSub : cols ⊆ tailColsAt n boundary terminal k includeEmpty)
    (labels : ∀ c ∈ cols, label n c = g) :
    |foldGroupOn n A B s boundary terminal C 1 rows cols| ≤
      tailFee 1 (comparisonCost (ShiftedTailTransport.comparisonAddressSize n))*
        weightedEnergyPrice (2^(k.1-1)) (2^k.2) (reference n) (halfRadius (B-A):ℝ) rho E :=
  box_bound_with_windows theta height large hn ha hab hb wide li si choices degree recip density rho0 C g
    rowsSub colsSub labels none (by simp)

set_option maxHeartbeats 600000 in
/-- By keeping the two mark classes separate until the parity sum,
the actual guarded coefficient incurs no extra mode multiplier. -/
theorem witnessed_identity_bound {n A B s : ℕ} {boundary rho : ℝ} {terminal : ℕ → ℤ} {k : Cell}
    {includeEmpty : Bool}
    (theta : LegendreP2.DyadicPrimeMass.Theta4) (height : 846 ≤ logReference n)
    (large : 3 ≤ cutoff n) (hn : 2 ≤ n) (ha : n^2 ≤ A) (hab : A ≤ B) (hb : B ≤ n^2+2*n)
    (wide : 2 ≤ B-A) (li : 0 < k.1) (si : 4 ≤ k.2)
    (choices : ∀ p ∈ ordinarySet (reference n), ∃ w > 0, (terminal p,w) ∈ law p)
    (degree : log ((2^k.1:ℕ):ℝ)+log ((2^k.2:ℕ):ℝ) ≤ (11/20:ℝ)*logReference n)
    (density : ((tailRowsAt n boundary terminal k).card:ℝ) ≤ rho*(2^k.2:ℕ)) (rho0 : 0 ≤ rho)
    (C : Cuts n includeEmpty) :
    let rows := tailRowsAt n boundary terminal k
    let cols := witnessedTailColsAt n boundary terminal k includeEmpty
    let F (g : Bool×Bool) := guardedEnergy n boundary (witnessedGroup n boundary terminal k includeEmpty g)
    let R := (halfRadius (B-A):ℝ)
    let P := 2^(k.1-1)
    let N := 2^k.2
    |foldGroupOn n A B s boundary terminal C 1 rows cols| ≤
      (tailFee 1 (comparisonCost (ShiftedTailTransport.comparisonAddressSize n))*
        weightedEnergyPrice P N (reference n) R rho 1) *
      (sqrt 2*(sqrt (F (false,false)+F (false,true))+sqrt (F (true,false)+F (true,true)))) := by
  intro rows cols F R P N
  let J := tailFee 1 (comparisonCost (ShiftedTailTransport.comparisonAddressSize n))
  let T := weightedEnergyPrice P N (reference n) R rho 1
  let I := witnessedGroup n boundary terminal k includeEmpty
  let S (g : Bool×Bool) := foldGroupOn n A B s boundary terminal C 1 rows (I g)
  have E0 (g) : 0 ≤ F g := by unfold F guardedEnergy; positivity
  have R0 : 0 ≤ R := Nat.cast_nonneg _
  have T0 := WeightedOddEnergyTensor.price_nonneg P N (X:=reference n) (E:=1) R0 rho0
  have J0 : 0 ≤ J := by
    have size : 1 ≤ ShiftedTailTransport.comparisonAddressSize n :=
      (by norm_num : (1:ℝ) ≤ 1000000).trans (le_max_right _ _)
    have C0 : 0 ≤ comparisonCost (ShiftedTailTransport.comparisonAddressSize n) := by
      unfold comparisonCost
      linarith only [log_nonneg size]
    unfold J tailFee
    positivity
  have each (g) : |S g| ≤ J*weightedEnergyPrice P N (reference n) R rho (F g) := by
    have sub : I g ⊆ tailColsAt n boundary terminal k includeEmpty :=
      (filter_subset _ _).trans inter_subset_left
    exact box_bound theta height large hn ha hab hb wide li si choices degree le_rfl density rho0 C g
      (fun _ h => h) sub (fun _ h => (mem_filter.mp h).2)
  have eq (g) : weightedEnergyPrice P N (reference n) R rho (F g) = sqrt (F g)*T := by
    simpa only [mul_one] using WeightedOddEnergyTensor.price_scale P N (reference n) R rho 1 (E0 g)
  rw [witnessed_group_sum C (by decide : 0 < (1:ℕ))]
  calc
    _ ≤ ∑ g : Bool×Bool, |S g| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ g : Bool×Bool,J*weightedEnergyPrice P N (reference n) R rho (F g) :=
      sum_le_sum fun g _ => each g
    _ = (J*T)*(∑ g : Bool×Bool,sqrt (F g)) := by
      rw [mul_sum]
      exact sum_congr rfl fun g _ => by rw [eq]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (parity_group_norm F E0) (mul_nonneg J0 T0)

#print axioms box_bound
#print axioms box_bound_with_windows
#print axioms guardedEnergy_le
#print axioms parity_group_norm
#print axioms witnessed_identity_bound

end
end OppermannP2.ActualMarkedIdentityBox
