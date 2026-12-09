import CompleteSincPhysical
import CompleteSincShellTransport
import ActualMarkedIdentityBox
import D9Ray1077Empty
import Batteries.Tactic.OpenPrivate

/-! Complete Fourier pricing on the actual nonempty identity fold. The
long coefficient includes its mark taper before taking reciprocal energy. -/
namespace OppermannP2.D9NonemptyIdentity1077

open Finset Real LegendreP2 LegendreP2.Comparison TentTailCount
open LegendreP2.DyadicPrimeMass (Theta4)
open LegendreP2.FullScore (Cell)
open HeadTailBoxKernel (tailFee divided_axis_identity)
open ScoreSievePhysicalPackets (columnWord mark)
open ScoreSievePhysicalAxes (allMarks markCoefficient)
open ShiftedExceptional1230 (boundary)
open ShiftedTailTransport (label foldGroupOn guardedColumnAt tailRowsAt tailColsAt comparisonAddressSize)
open ActualMarkedIdentityBox (guardedEnergy parity_group_norm)
open CompleteSincCorrelation (diagonalFactor tensorPrice bounded_tensor)
open D9Ray1230Assembly (Chart mainBoxes admissibleTerminal)
open D9Ray1077Assembly (witnessedLow witnessed_low_subset)
open D9Ray1077Empty (nonemptyLow)
open TailHeight (height2 height2_log)
open PrefixCrossedMomentsAudit (dyad)
open private short_read_at long_read_at group_bound_factored from ShiftedTailTransport
open private cast_axis dyad_add dyad_order dyad_rpow from
  OppermannP2.Analytic.HeadTail.PrefixCrossedMomentsAudit
open scoped Classical

noncomputable section

def columns (n : ℕ) (terminal : ℕ → ℤ) (k : Cell) : Finset ℕ :=
  (witnessedLow n terminal k).filter fun c => columnWord n c ≠ []

def group (n : ℕ) (cols : Finset ℕ) (g : Bool×Bool) : Finset ℕ :=
  cols.filter fun c => label n c = g

def modeColumns (n : ℕ) (cols : Finset ℕ) (mode : Bool) : Finset ℕ :=
  cols.filter fun c => (label n c).1 = mode

def boxNorm (n : ℕ) (M : ℕ) (cols : Finset ℕ) : ℝ :=
  sqrt (2*(M:ℝ)*guardedEnergy n boundary (modeColumns n cols false)) +
    sqrt (2*(M:ℝ)*guardedEnergy n boundary (modeColumns n cols true))

def positiveFactor (M N : ℕ) (X rho : ℝ) : ℝ :=
  160*rho*(M:ℝ)^(1/2:ℝ)*N/X^(3/8:ℝ)

def inverseFactor (M N : ℕ) (X : ℝ) : ℝ :=
  140*((M:ℝ)*N)^(5/4:ℝ)/X^(3/4:ℝ)

def tailFactor (M N : ℕ) (X r : ℝ) : ℝ :=
  256*(M:ℝ)^2*(N:ℝ)^3/(π^2*r*X)

theorem columns_subset (n : ℕ) (terminal : ℕ → ℤ) (k : Cell) :
    columns n terminal k ⊆ tailColsAt n boundary terminal k true :=
  (filter_subset _ _).trans ((witnessed_low_subset n terminal k).trans inter_subset_left)

/-- Partition every actual column into its mark class and suffix
parity. The finite sum here is over four labels, regardless of height. -/
theorem fold_eq_group_sum {n A B s : ℕ} {terminal : ℕ → ℤ} {k : Cell}
    (chart : Chart n) :
    nonemptyLow n A B s terminal k chart =
      ∑ g : Bool×Bool, foldGroupOn n A B s boundary terminal (chart k s) 1
        (tailRowsAt n boundary terminal k) (group n (columns n terminal k) g) := by
  simp only [nonemptyLow,foldGroupOn,divided_axis_identity]
  rw [sum_comm (s := (univ : Finset (Bool×Bool)))]
  apply sum_congr rfl
  intro d _
  exact (sum_fiberwise_of_maps_to (fun c _ => mem_univ (label n c))
    (fun c => ShiftedTailTransport.payoffAt n A B s boundary terminal (chart k s) (1*d) (1*c))).symm

private theorem energy_nonneg (n : ℕ) (cols : Finset ℕ) : 0 ≤ guardedEnergy n boundary cols :=
  sum_nonneg (fun _ _ => sq_nonneg _)

theorem mode_energy_eq (n : ℕ) (cols : Finset ℕ) (mode : Bool) :
    guardedEnergy n boundary (group n cols (mode,false)) +
      guardedEnergy n boundary (group n cols (mode,true)) =
    guardedEnergy n boundary (modeColumns n cols mode) := by
  have left : group n cols (mode,false) =
      (modeColumns n cols mode).filter (fun c => (label n c).2=false) := by
    ext c
    simp only [group,modeColumns,mem_filter,Prod.ext_iff]
    tauto
  have right : group n cols (mode,true) =
      (modeColumns n cols mode).filter (fun c => ¬(label n c).2=false) := by
    ext c
    simp only [group,modeColumns,mem_filter,Prod.ext_iff,Bool.not_eq_false]
    tauto
  rw [left,right]
  exact sum_filter_add_sum_filter_not (modeColumns n cols mode) (fun c => (label n c).2=false) _

theorem group_norm_le (n M : ℕ) (cols : Finset ℕ) :
    (∑ g : Bool×Bool, sqrt ((M:ℝ)*guardedEnergy n boundary (group n cols g))) ≤ boxNorm n M cols := by
  have H := parity_group_norm (fun g => (M:ℝ)*guardedEnergy n boundary (group n cols g))
    (fun g => mul_nonneg (Nat.cast_nonneg M) (energy_nonneg n _))
  rw [←mul_add,←mul_add,mode_energy_eq,mode_energy_eq,mul_add] at H
  simpa only [boxNorm,mul_assoc,sqrt_mul (by norm_num : (0:ℝ)≤2)] using H

private theorem guarded_weight_le {n : ℕ} {terminal : ℕ → ℤ} {k : Cell}
    (Lp : 0 < logReference n) (large : 3 ≤ cutoff n)
    (cols : Finset ℕ) (sub : cols ⊆ tailColsAt n boundary terminal k true) :
    ∀ c ∈ cols, ‖guardedColumnAt n boundary c‖ ≤ 1 := by
  intro c hc
  refine (ShiftedTailTransport.guardedColumn_norm_le n boundary c).trans ?_
  have legal : mark n c ∈ allMarks (reference n) := (long_read_at large (sub hc)).2.1
  rcases mem_insert.mp legal with one | tagged
  · norm_num [markCoefficient,one]
  · have nonunit := (ScoreSievePhysical.mem_markedPrimes.mp tagged).1.ne_one
    obtain ⟨pos,cap⟩ := ScoreSievePhysical.markWeight_bounds Lp tagged
    rw [markCoefficient,ite_eq_right nonunit,abs_neg,abs_of_pos pos]
    exact cap.trans (by norm_num)

private theorem group_price {n A B s : ℕ} {terminal : ℕ → ℤ} {k : Cell}
    (theta : Theta4) (logHeight : 124 ≤ logReference n) (large : 3 ≤ cutoff n)
    (choices : admissibleTerminal n terminal) (chart : Chart n) (g : Bool×Bool)
    {rows cols : Finset ℕ} (rowsSub : rows ⊆ tailRowsAt n boundary terminal k)
    (colsSub : cols ⊆ group n (columns n terminal k) g) {price : ℝ} (price0 : 0 ≤ price)
    (raw : Bounded rows cols
      (fun d m => guardedColumnAt n boundary m*(ScoreSieveOddTent.discrepancy (B-A) A (d*m):ℂ)) price) :
    |foldGroupOn n A B s boundary terminal (chart k s) 1 rows cols| ≤ tailFee 1 (ScoreSieveWordMasks.comparisonCost (comparisonAddressSize n))*price := by
  have sub : cols ⊆ tailColsAt n boundary terminal k true :=
    colsSub.trans ((filter_subset _ _).trans (columns_subset n terminal k))
  simpa only [one_mul,ShiftedTailTransport.groupComparisonFee] using
    group_bound_factored (e:=1) theta logHeight large (by decide) choices (chart k s) g
      rowsSub sub (fun _ h => (mem_filter.mp (colsSub h)).2) none (by simp)
      price0 (w:=1) zero_le_one (guardedColumnAt n boundary) (fun _ => 1)
      (fun _ _ => by simp) (fun _ _ => by simp)
      (by simpa only [divided_axis_identity,one_mul] using raw)

private theorem comparison_nonneg (n : ℕ) :
    0 ≤ tailFee 1 (ScoreSieveWordMasks.comparisonCost (comparisonAddressSize n)) := by
  have size : 1 ≤ comparisonAddressSize n :=
    (by norm_num : (1:ℝ) ≤ 1000000).trans (le_max_right _ _)
  have C0 : 0 ≤ ScoreSieveWordMasks.comparisonCost (comparisonAddressSize n) := by
    unfold ScoreSieveWordMasks.comparisonCost
    linarith only [log_nonneg size]
  unfold tailFee
  positivity

/-- The same complete sinc estimate prices all occupied identity
boxes. Each label retains its passing rows and columns before pricing
the joint positive-frequency contribution. -/
theorem box_bound_on_support {n A B s : ℕ} {terminal : ℕ → ℤ} {k : Cell}
    (theta : Theta4) (hn : 2 ≤ n) (ha : n^2 ≤ A) (hab : A ≤ B) (hb : B ≤ n^2+2*n) (wide : 2 ≤ B-A)
    (height : 1077 ≤ height2 n) (large : 3 ≤ cutoff n) (choices : admissibleTerminal n terminal)
    (hit : k ∈ mainBoxes n terminal)
    (radius : 0.4949*dyad (height2 n/2) ≤ (halfRadius (B-A):ℝ)) (chart : Chart n)
    (rows cols : Bool×Bool → Finset ℕ) (rho : Bool×Bool → ℝ)
    (rowsSub : ∀ g, rows g ⊆ tailRowsAt n boundary terminal k)
    (colsSub : ∀ g, cols g ⊆ group n (columns n terminal k) g)
    (inactiveRow : ∀ g, ∀ d ∈ tailRowsAt n boundary terminal k, d ∉ rows g →
      ∀ m ∈ group n (columns n terminal k) g,
        ShiftedTailTransport.payoffAt n A B s boundary terminal (chart k s) d m = 0)
    (inactiveCol : ∀ g, ∀ m ∈ group n (columns n terminal k) g, m ∉ cols g →
      ∀ d ∈ tailRowsAt n boundary terminal k,
        ShiftedTailTransport.payoffAt n A B s boundary terminal (chart k s) d m = 0)
    (rho0 : ∀ g, 0 ≤ rho g) (rho1 : ∀ g, rho g ≤ 1)
    (harmonic : ∀ g, (∑ d ∈ rows g,1/(d:ℝ)) ≤ rho g) :
    let M := 2^k.1
    let N := 2^k.2
    let X := reference n
    let r : ℝ := halfRadius (B-A)
    |nonemptyLow n A B s terminal k chart| ≤
      tailFee 1 (ScoreSieveWordMasks.comparisonCost (comparisonAddressSize n))*r*
        (boxNorm n M (columns n terminal k)*
          (diagonalFactor M N r+inverseFactor M N X)+
          (∑ g : Bool×Bool, sqrt ((M:ℝ)*guardedEnergy n boundary (cols g))*positiveFactor M N X (rho g)) + 4*tailFactor M N X r) := by
  intro M N X r
  let h := height2 n
  let P : ℕ := 2^(k.1-1)
  let T : ℕ := 2^(k.2-1)
  let R := tailRowsAt n boundary terminal k
  let C := columns n terminal k
  let E (g : Bool×Bool) := guardedEnergy n boundary (cols g)
  let J := tailFee 1 (ScoreSieveWordMasks.comparisonCost (comparisonAddressSize n))
  let f := diagonalFactor M N r+inverseFactor M N X
  let t := tailFactor M N X r
  have L := D9Ray1077EmptyTensor.log_floor height
  have hL : 124 ≤ logReference n := by linarith only [L]
  have xp : 0 < X := by dsimp [X]; positivity
  have i0 : 0 < k.1 := by
    have span := (mem_filter.mp (mem_filter.mp hit).1).2.1
    exact_mod_cast (show (0:ℝ) < k.1 by linarith only [span,height])
  have j0 : 0 < k.2 := by have := D9Ray1230Assembly.main_boxes_short hit; omega
  have pow_eq (q : ℕ) (hq : 0 < q) : 2*2^(q-1) = (2^q : ℕ) := by
    nth_rw 2 [show q = (q-1)+1 by omega]
    rw [pow_succ,mul_comm]
  have peq : 2*P = M := pow_eq k.1 i0
  have teq : 2*T = N := pow_eq k.2 j0
  have np : 0 < N := by dsimp [N]; positivity
  have dim := OccupiedBoxGeometry.box_bounds_at (by linarith only [L] : 1 ≤ logReference n)
    (by norm_num [boundary]) choices (D9Ray1230Assembly.main_boxes_covered hit)
  have g := SincPhysicalDiagonal.of_height height i0 dim.1 (D9Ray1230Assembly.main_boxes_short hit) radius
  have short (d : ℕ) (hd : d ∈ R) : N ≤ d ∧ d < 2*N ∧ Odd d := by
    have proof := short_read_at large hd
    exact ⟨(mem_Ico.mp proof.2.1).1,(mem_Ico.mp proof.2.1).2,proof.2.2.1⟩
  have Xeq : X = dyad h := by
    unfold dyad
    rw [rpow_def_of_pos (by norm_num),mul_comm,height2_log,exp_log xp]
  have root : sqrt X = dyad (h/2) := by
    rw [Xeq,sqrt_eq_rpow,dyad_rpow]
    congr 1
    ring
  have rad : 0.4949*sqrt X ≤ r := by rw [root]; exact radius
  have rTop : r ≤ sqrt X := by
    have rn : halfRadius (B-A) ≤ n := by unfold halfRadius; omega
    have nroot : (n:ℝ) ≤ sqrt X := by
      rw [le_sqrt (Nat.cast_nonneg n) xp.le]
      change (n:ℝ)^2 ≤ ((n^2+2*n:ℕ):ℝ)
      exact_mod_cast (Nat.le_add_right (n^2) (2*n))
    have cast : r ≤ (n:ℝ) := Nat.cast_le.mpr rn
    exact cast.trans nroot
  have space : 2 ≤ X/(16*r*(N:ℝ)) := by
    have jcap : (5:ℝ)+k.2 ≤ h/2 := by
      norm_num [boundary] at dim
      linarith only [height,dim.2.1]
    have scales := dyad_order jcap
    have big : 32*(N:ℝ) ≤ sqrt X := by
      rw [root]
      unfold N
      rw [cast_axis,show (32:ℝ)=dyad 5 by norm_num [dyad],←dyad_add]
      exact scales
    have rp : 0 < r := g.radius_pos
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      _ = r*(32*(N:ℝ)) := by ring
      _ ≤ sqrt X*sqrt X := mul_le_mul rTop big (by positivity) (sqrt_nonneg _)
      _ = X := mul_self_sqrt xp.le
  have degree : log (M:ℝ)+log (N:ℝ) ≤ (11/20:ℝ)*logReference n := by
    unfold M N
    push_cast
    rw [log_pow,log_pow,←add_mul]
    have out := mul_le_mul_of_nonneg_right dim.2.2 (log_nonneg (by norm_num : (1:ℝ)≤2))
    rw [mul_assoc,height2_log] at out
    norm_num at out ⊢
    exact out
  have f0 : 0 ≤ f := by unfold f diagonalFactor inverseFactor; positivity
  have r0 : 0 ≤ r := g.radius_pos.le
  have jpos := comparison_nonneg n
  have each (mode : Bool×Bool) :
      |foldGroupOn n A B s boundary terminal (chart k s) 1 R (group n C mode)| ≤
        J*(r*(sqrt ((M:ℝ)*E mode)*f+
          sqrt ((M:ℝ)*E mode)*positiveFactor M N X (rho mode)+t)) := by
    have fold_eq : foldGroupOn n A B s boundary terminal (chart k s) 1 R (group n C mode) =
        foldGroupOn n A B s boundary terminal (chart k s) 1 (rows mode) (cols mode) := by
      simp only [foldGroupOn,divided_axis_identity,one_mul]
      symm
      calc
        _ = ∑ d∈rows mode,∑ m∈group n C mode,
            ShiftedTailTransport.payoffAt n A B s boundary terminal (chart k s) d m := by
          apply sum_congr rfl
          intro d hd
          exact sum_subset (colsSub mode) (fun m hm outside => inactiveCol mode m hm outside d (rowsSub mode hd))
        _ = _ := sum_subset (rowsSub mode) (fun d hd outside => sum_eq_zero fun m hm =>
          inactiveRow mode d hd outside m hm)
    rw [fold_eq]
    have cSub : cols mode ⊆ tailColsAt n boundary terminal k true :=
      (colsSub mode).trans ((filter_subset _ _).trans (columns_subset n terminal k))
    have long : cols mode ⊆ Ico M (2*M) :=
      fun _ hm => (long_read_at large (cSub hm)).2.2.1
    have odd : ∀ c ∈ cols mode, Odd c :=
      fun _ hc => (long_read_at large (cSub hc)).2.2.2.1
    have ten := bounded_tensor (P:=P) (T:=T) (E:=E mode) (rho:=rho mode) (cols mode) (rows mode)
      (guardedColumnAt n boundary) hn ha hab hb wide (by linarith only [hL]) (by dsimp [P]; positivity)
      (by dsimp [T]; positivity) (rho0 mode) (rho1 mode)
      (by rw [peq,show 4*P=2*M by rw [←peq]; ring]; exact long) odd
      (by rw [teq,show 4*T=2*N by rw [←teq]; ring]; exact fun d hd => short d (rowsSub mode hd))
      (by rw [peq,teq]; exact degree) le_rfl
      (guarded_weight_le (by linarith only [hL]) large _ cSub) (harmonic mode)
      (by rw [peq,teq]; exact g) rad (by rw [teq]; exact space)
    rw [peq,teq] at ten
    have price0 : 0 ≤ tensorPrice M N X r (E mode) (rho mode) := by
      have hρ := rho0 mode
      unfold tensorPrice diagonalFactor
      positivity
    refine (group_price theta hL large choices chart mode (rowsSub mode) (colsSub mode) price0 ten).trans_eq ?_
    unfold f t positiveFactor inverseFactor tailFactor tensorPrice J
    ring
  have actualNorm : (∑ g : Bool×Bool,sqrt ((M:ℝ)*E g)) ≤ boxNorm n M C := by
    refine (sum_le_sum (g:=fun g => sqrt ((M:ℝ)*guardedEnergy n boundary (group n C g))) (fun g _ => ?_)).trans
      (group_norm_le n M C)
    exact sqrt_le_sqrt (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (colsSub g)
      (fun _ _ _ => sq_nonneg _)) (Nat.cast_nonneg _))
  calc
    _ ≤ ∑ g : Bool×Bool,|foldGroupOn n A B s boundary terminal (chart k s) 1 R (group n C g)| := by
      rw [fold_eq_group_sum]
      exact abs_sum_le_sum_abs _ _
    _ ≤ ∑ g : Bool×Bool,J*(r*(sqrt ((M:ℝ)*E g)*f+
        sqrt ((M:ℝ)*E g)*positiveFactor M N X (rho g)+t)) := sum_le_sum (fun g _ => each g)
    _ = J*r*((∑ g : Bool×Bool,sqrt ((M:ℝ)*E g))*f+
        (∑ g : Bool×Bool,sqrt ((M:ℝ)*E g)*positiveFactor M N X (rho g))+4*t) := by
      simp only [mul_assoc,←mul_sum,sum_add_distrib,←sum_mul,sum_const,card_univ,Fintype.card_prod,
        Fintype.card_bool,nsmul_eq_mul]
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add
      (add_le_add (mul_le_mul_of_nonneg_right actualNorm f0) le_rfl) le_rfl) (mul_nonneg jpos r0)

/-- The universal odd-row envelope applies to every Fourier box. -/
theorem box_bound {n A B s : ℕ} {terminal : ℕ → ℤ} {k : Cell}
    (theta : Theta4) (hn : 2 ≤ n) (ha : n^2 ≤ A) (hab : A ≤ B) (hb : B ≤ n^2+2*n) (wide : 2 ≤ B-A)
    (height : 1077 ≤ height2 n) (large : 3 ≤ cutoff n) (choices : admissibleTerminal n terminal)
    (hit : k ∈ mainBoxes n terminal)
    (radius : 0.4949*dyad (height2 n/2) ≤ (halfRadius (B-A):ℝ)) (chart : Chart n) :
    let M := 2^k.1
    let N := 2^k.2
    let X := reference n
    let r : ℝ := halfRadius (B-A)
    |nonemptyLow n A B s terminal k chart| ≤
      tailFee 1 (ScoreSieveWordMasks.comparisonCost (comparisonAddressSize n))*r*
        (boxNorm n M (columns n terminal k)*
          (diagonalFactor M N r+positiveFactor M N X (1/2)+inverseFactor M N X)+4*tailFactor M N X r) := by
  intro M N X r
  let R := tailRowsAt n boundary terminal k
  let C := columns n terminal k
  let T : ℕ := 2^(k.2-1)
  let P := positiveFactor M N X (1/2)
  have j0 : 0 < k.2 := by have := D9Ray1230Assembly.main_boxes_short hit; omega
  have teq : 2*T = N := by
    unfold T N
    nth_rw 2 [show k.2=(k.2-1)+1 by omega]
    rw [pow_succ,mul_comm]
  have harmonic : (∑ d ∈ R, 1/(d:ℝ)) ≤ 1/2 := by
    apply CompleteSincShellTransport.short_harmonic_half R (P:=T) (by dsimp [T]; positivity)
    rw [teq,show 4*T=2*N by rw [←teq]; ring]
    intro d hd
    have proof := short_read_at large hd
    exact ⟨(mem_Ico.mp proof.2.1).1,(mem_Ico.mp proof.2.1).2,proof.2.2.1⟩
  have raw := box_bound_on_support (s:=s) theta hn ha hab hb wide height large choices hit radius chart
    (fun _ => R) (group n C) (fun _ => 1/2) (fun _ => Subset.rfl) (fun _ => Subset.rfl)
    (fun _ _ inside outside => (outside inside).elim) (fun _ _ inside outside => (outside inside).elim)
    (fun _ => by norm_num) (fun _ => by norm_num)
    (fun _ => harmonic)
  dsimp only at raw
  rw [←sum_mul] at raw
  refine raw.trans ?_
  have common : 0 ≤ tailFee 1 (ScoreSieveWordMasks.comparisonCost (comparisonAddressSize n))*r :=
    mul_nonneg (comparison_nonneg n) (Nat.cast_nonneg _)
  apply mul_le_mul_of_nonneg_left _ common
  change boxNorm n M C*(diagonalFactor M N r+inverseFactor M N X) +
      (∑ g : Bool×Bool,sqrt ((M:ℝ)*guardedEnergy n boundary (group n C g)))*P+4*tailFactor M N X r ≤ _
  calc
    _ ≤ boxNorm n M C*(diagonalFactor M N r+inverseFactor M N X) +
        boxNorm n M C*P+4*tailFactor M N X r :=
      add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right (group_norm_le n M C) (by unfold P positiveFactor; positivity))) le_rfl
    _ = _ := by unfold P; ring

#print axioms box_bound_on_support
#print axioms box_bound

end
end OppermannP2.D9NonemptyIdentity1077
