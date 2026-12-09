import ShiftedWitnessedFoldMoments
import ShiftedFoldPaid

/-! Payment of the signed nonidentity terms on exactly the witnessed
columns in the Möbius expansion at the new long cap. -/

namespace OppermannP2.ShiftedWitnessedFoldPaid

open Finset Real
open TentTailCount (logReference reference cutoff)
open LegendreP2.FullScore (Cell)
open LegendreP2.DyadicPrimeMass (Theta4)
open ScoreSieveCoprime (eligible dividedAxis mem_dividedAxis quotientBase quotientBase_pos)
open ScoreSieveShiftedMass (triangularMean shiftWidth mean_const mean_mono)
open ScoreSieveWordMasks (comparisonCost)
open ScoreSievePhysicalAxes (ordinarySet)
open ScoreSievePhysicalPackets (mark)
open ScoreSievePhysical (markedPrimes mem_markedPrimes markWeight markWeight_bounds)
open EulerScoreLaw (law)
open HeadTailDisjointAudit (modeWeight)
open HeadTailPhysicalCuts (columnMode)
open HeadTailBoxKernel (tailFee)
open ShiftedTailTransport
open ShiftedFoldTensor (quotientPrice quotient_discrepancy quotientPrice_nonneg quotient_energy)
open ShiftedFoldPaid (reciprocalEnergy foldedFee)
open ShiftedWitnessedFoldMoments
open OccupiedSupport (boxesAt)
open PrefixCrossedMomentsAudit (dyad)
open TailHeight (height2 height2_log)
open private short_read_at long_read_at group_bound_factored longSign positiveWeight from ShiftedTailTransport
open private witnessed_long_read from ShiftedWitnessedFoldMoments
open private abs_mean_le from ShiftedFoldPaid
open scoped Classical

noncomputable section

private theorem J_nonneg (n : ℕ) : 0 ≤ comparisonCost (comparisonAddressSize n) := by
  have addr : 1 ≤ comparisonAddressSize n :=
    (by norm_num : (1:ℝ) ≤ 1000000).trans (le_max_right _ _)
  unfold comparisonCost
  positivity [log_nonneg addr]

private theorem tailFee_nonneg {n e : ℕ} (hne : e ≠ 1) :
    0 ≤ tailFee e (comparisonCost (comparisonAddressSize n)) := by
  unfold tailFee
  rw [ite_eq_right hne]
  positivity [J_nonneg n]

private theorem longSign_bound {n c : ℕ} {terminal : ℕ → ℤ} {k : Cell}
    {includeEmpty : Bool} {b : ℝ} (height : 124 ≤ logReference n) (large : 3 ≤ cutoff n)
    (hc : c∈tailColsAt n b terminal k includeEmpty) :
    |longSign n c| ≤ modeWeight (columnMode n c) := by
  unfold longSign
  simp only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,mul_one]
  rcases mem_insert.mp (long_read_at large hc).2.1 with one | marked
  · norm_num [columnMode,ScoreSievePhysicalAxes.markChecked,modeWeight,ScoreSievePhysicalAxes.markCoefficient,one]
  · have nonunit := (mem_markedPrimes.mp marked).1.ne_one
    obtain ⟨pos,hi⟩ := markWeight_bounds (by linarith only [height]) marked
    have mode : columnMode n c = true := by simp [columnMode,ScoreSievePhysicalAxes.markChecked,nonunit]
    rw [mode,modeWeight,ScoreSievePhysicalAxes.markCoefficient,ite_eq_right nonunit,abs_neg]
    change |markWeight (logReference n) (mark n c)| ≤ 0.74
    rwa [abs_of_pos pos]

theorem group_price_at {n A B s e : ℕ} {terminal : ℕ → ℤ} {k : Cell}
    {includeEmpty : Bool} {split : ℝ} {cols : Finset ℕ}
    (theta : Theta4) (height : 124 ≤ logReference n) (large : 3 ≤ cutoff n) (ep : 0 < e)
    (choices : ∀ p ∈ ordinarySet (reference n), ∃ w > 0, (terminal p,w) ∈ law p)
    (C : Cuts n includeEmpty) (g : Bool×Bool)
    (subset : cols⊆tailColsAt n split terminal k includeEmpty)
    (labels : ∀ c∈cols,label n c = g) {S : ℝ} (S0 : 0 ≤ S)
    (raw : LegendreP2.Comparison.Bounded (dividedAxis (tailRowsAt n split terminal k) e) (dividedAxis cols e)
      (fun a b => (ScoreSieveOddTent.discrepancy (B-A) A ((e*a)*(e*b)):ℂ)) S) :
    |foldGroupOn n A B s split terminal C e (tailRowsAt n split terminal k) cols| ≤
      modeWeight g.1*(tailFee e (comparisonCost (comparisonAddressSize n))*S) := by
  let w := modeWeight g.1
  let v (b : ℕ) : ℂ := ((if columnGuardAt n split (e*b) then longSign n (e*b)/w else 0 :ℝ):ℂ)
  have wp : 0 < w := positiveWeight g.1
  refine group_bound_factored (boundary:=split) theta height large ep choices C g Subset.rfl subset labels
    none (by simp) S0 wp.le (fun _ => 1) v ?_ ?_ (by simpa only [one_mul] using raw)
  · intro b hb
    have physical := (mem_dividedAxis ep).mp hb
    unfold v
    by_cases ok : columnGuardAt n split (e*b)
    · rw [ite_eq_left ok,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos wp]
      have sign := longSign_bound height large (subset physical)
      have mode : columnMode n (e*b) = g.1 := congrArg Prod.fst (labels _ physical)
      rw [mode] at sign
      exact (div_le_one wp).mpr sign
    · simp [ok]
  · intro b _
    unfold v guardedColumnAt
    by_cases ok : columnGuardAt n split (e*b)
    · rw [ite_eq_left ok,ite_eq_left ok,mul_one,←Complex.ofReal_mul]
      congr 1
      field_simp [wp.ne']
      exact mul_comm _ _
    · simp [ok]

private theorem group_price {n A B s e : ℕ} {terminal : ℕ → ℤ} {k : Cell}
    {includeEmpty : Bool} {cols : Finset ℕ}
    (theta : Theta4) (height : 124 ≤ logReference n) (large : 3 ≤ cutoff n) (ep : 0 < e)
    (choices : ∀ p ∈ ordinarySet (reference n), ∃ w > 0, (terminal p,w) ∈ law p)
    (C : Cuts n includeEmpty) (g : Bool×Bool)
    (subset : cols⊆tailColsAt n boundary terminal k includeEmpty)
    (labels : ∀ c∈cols,label n c = g) {S : ℝ} (S0 : 0 ≤ S)
    (raw : LegendreP2.Comparison.Bounded (dividedAxis (tailRowsAt n boundary terminal k) e) (dividedAxis cols e)
      (fun a b => (ScoreSieveOddTent.discrepancy (B-A) A ((e*a)*(e*b)):ℂ)) S) :
    |foldGroupOn n A B s boundary terminal C e (tailRowsAt n boundary terminal k) cols| ≤
      modeWeight g.1*(tailFee e (comparisonCost (comparisonAddressSize n))*S) :=
  group_price_at theta height large ep choices C g subset labels S0 raw

theorem degree_at {n : ℕ} {terminal : ℕ → ℤ} {k : Cell} {b : ℝ}
    (height : 1 ≤ logReference n) (splitUpper : b ≤ 0.467)
    (choices : ∀ q ∈ ordinarySet (reference n), ∃ w > 0, (terminal q,w) ∈ law q)
    (hit : k∈boxesAt n 0 b terminal) :
    log ((2^k.1:ℕ):ℝ)+log ((2^k.2:ℕ):ℝ) ≤ (11/20:ℝ)*logReference n := by
  have area := (OccupiedBoxGeometry.box_bounds_at height splitUpper choices hit).2.2
  push_cast
  rw [log_pow,log_pow,←add_mul,←height2_log,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (by simpa only [show (11/20:ℝ)=0.55 by norm_num] using area)
    (log_nonneg (by norm_num))

private theorem degree {n : ℕ} {terminal : ℕ → ℤ} {k : Cell}
    (height : 1 ≤ logReference n)
    (choices : ∀ q ∈ ordinarySet (reference n), ∃ w > 0, (terminal q,w) ∈ law q)
    (hit : k∈boxesAt n 0 boundary terminal) :
    log ((2^k.1:ℕ):ℝ)+log ((2^k.2:ℕ):ℝ) ≤ (11/20:ℝ)*logReference n :=
  degree_at height (by norm_num [boundary]) choices hit

/-- Price one signed, geometrically live nonidentity quotient after any
restriction of the witnessed columns. -/
theorem witnessed_fold_price_on {n A B s e : ℕ} {terminal : ℕ → ℤ} {k : Cell} {includeEmpty : Bool}
    {T : Finset ℕ}
    (theta : Theta4) (hn : 2 ≤ n) (ha : n^2 ≤ A) (hab : A ≤ B) (hb : B ≤ n^2+2*n) (wide : 2 ≤ B-A)
    (height : 124 ≤ logReference n) (large : 3 ≤ cutoff n)
    (choices : ∀ q ∈ ordinarySet (reference n), ∃ w > 0, (terminal q,w) ∈ law q)
    (hit : k∈boxesAt n 0 boundary terminal)
    (he : e∈divisors n terminal k includeEmpty) (C : Cuts n includeEmpty)
    (witnessed : T ⊆ witnessedTailColsAt n boundary terminal k includeEmpty) :
    |(ArithmeticFunction.moebius e:ℝ)*
      foldGroupOn n A B s boundary terminal C e (tailRowsAt n boundary terminal k) T| ≤
      foldedFee (comparisonCost (comparisonAddressSize n))*
        quotientPrice n A B e (2^k.1) (2^k.2) (1/quotientBase (2^k.1) e) (density n terminal e k) := by
  let R := tailRowsAt n boundary terminal k
  let Tgroup (g : Bool×Bool) := T.filter (fun c => label n c = g)
  let Egroup (g : Bool×Bool) := reciprocalEnergy (dividedAxis (Tgroup g) e)
  let J := comparisonCost (comparisonAddressSize n)
  let M : ℕ := 2^k.1
  let N : ℕ := 2^k.2
  let rho := density n terminal e k
  let price := quotientPrice n A B e M N 1 rho
  let group (g : Bool×Bool) := foldGroupOn n A B s boundary terminal C e R (Tgroup g)
  have eBig := (divisor_wheel he).1
  have ep : 0 < e := by omega
  have hne : e ≠ 1 := by omega
  have Mp : 0 < M := by dsimp [M]; positivity
  have Np : 0 < N := by dsimp [N]; positivity
  have rho0 : 0 ≤ rho := density_nonneg n terminal e k
  have p0 : 0 ≤ price := quotientPrice_nonneg n A B e M N 1 rho rho0
  have J0 : 0 ≤ tailFee e J := tailFee_nonneg hne
  have energy_nneg (I : Finset ℕ) : 0 ≤ reciprocalEnergy I :=
    sum_nonneg (fun _ _ => by positivity)
  have qpos : (0:ℝ) < quotientBase N e := Nat.cast_pos.mpr (quotientBase_pos Np ep)
  have densityEq : ((dividedAxis R e).card:ℝ) = rho*quotientBase N e := by
    simp only [rho,density,densityAt,R,N,div_mul_cancel₀ _ qpos.ne']
  have shortBox : R⊆Ico N (2*N) := fun _ hm => (short_read_at large hm).2.1
  have longBox : T⊆Ico M (2*M) := fun _ hc => (witnessed_long_read large (witnessed hc)).1
  have energy := HeadTailKernelEnergy.energy_le_quotient Mp ep longBox
  have estimate (g : Bool×Bool) :
      |group g| ≤ modeWeight g.1*(tailFee e J*quotientPrice n A B e M N (Egroup g) rho) := by
    have raw := quotient_discrepancy (e:=e) (M:=M) (N:=N) hn ha hab hb wide
      (le_trans (by norm_num) height) ep Mp Np (Tgroup g) R ((filter_subset _ _).trans longBox)
      shortBox (fun _ hc => (witnessed_long_read large (witnessed (mem_filter.mp hc).1)).2)
      (fun _ hm => (short_read_at large hm).2.2.1)
      (degree (le_trans (by norm_num) height) choices hit) (le_refl (Egroup g)) densityEq.le rho0
    exact group_price theta height large ep choices C g
      (fun _ hc => (mem_inter.mp (witnessed (mem_filter.mp hc).1)).1) (fun _ hc => (mem_filter.mp hc).2)
      (quotientPrice_nonneg n A B e M N _ rho rho0) raw
  have combined : (∑ g : Bool×Bool,modeWeight g.1*sqrt (Egroup g)) ≤
      1.644*sqrt (1/quotientBase M e) := by
    have bound := HeadTailDisjointAudit.grouped_reciprocal_norm (dividedAxis T e)
      (fun g => dividedAxis (Tgroup g) e) (fun z => label n (e*z)) (scale:=1) zero_le_one
      (fun g z hz => by
        obtain ⟨col,same⟩ := mem_filter.mp ((mem_dividedAxis ep).mp hz)
        exact ⟨(mem_dividedAxis ep).mpr col,same⟩)
    exact (by simpa only [Egroup,reciprocalEnergy,one_mul] using bound : _ ≤
      1.644*sqrt (reciprocalEnergy (dividedAxis T e))).trans
      (mul_le_mul_of_nonneg_left (sqrt_le_sqrt energy) (by norm_num))
  have modes : foldGroupOn n A B s boundary terminal C e R T = ∑ g : Bool×Bool,group g := by
    simp only [foldGroupOn,group]
    rw [sum_comm (s := (univ : Finset (Bool×Bool))) (t := dividedAxis R e)]
    apply sum_congr rfl
    intro a _
    have parts (g : Bool×Bool) : dividedAxis (Tgroup g) e =
        (dividedAxis T e).filter (fun z => label n (e*z)=g) := by
      ext z
      simp only [Tgroup,mem_dividedAxis ep,mem_filter]
    simp_rw [parts]
    exact (sum_fiberwise_of_maps_to (fun b _ => mem_univ (label n (e*b)))
      (fun b => payoffAt n A B s boundary terminal C (e*a) (e*b))).symm
  have moebius : |(ArithmeticFunction.moebius e:ℝ)| ≤ 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=e)
  rw [abs_mul,modes]
  refine (mul_le_of_le_one_left (abs_nonneg _) moebius).trans ?_
  calc
    _ ≤ ∑ g : Bool×Bool,|group g| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ g : Bool×Bool,modeWeight g.1*(tailFee e J*quotientPrice n A B e M N (Egroup g) rho) :=
      sum_le_sum fun g _ => estimate g
    _ = (tailFee e J*price)*∑ g : Bool×Bool,modeWeight g.1*sqrt (Egroup g) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro g _
      rw [quotient_energy n A B e M N rho (energy_nneg _)]
      dsimp only [price]
      ring
    _ ≤ (tailFee e J*price)*(1.644*sqrt (1/quotientBase M e)) :=
      mul_le_mul_of_nonneg_left combined (mul_nonneg J0 p0)
    _ = (1.644*tailFee e J)*quotientPrice n A B e M N (1/quotientBase M e) rho := by
      rw [quotient_energy n A B e M N rho (by positivity)]
      dsimp only [price]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (ShiftedFoldAggregate.nonidentity_fee e hne (J_nonneg n))
      (quotientPrice_nonneg n A B e M N _ rho rho0)

theorem witnessed_fold_price {n A B s e : ℕ} {terminal : ℕ → ℤ} {k : Cell} {includeEmpty : Bool}
    (theta : Theta4) (hn : 2 ≤ n) (ha : n^2 ≤ A) (hab : A ≤ B) (hb : B ≤ n^2+2*n) (wide : 2 ≤ B-A)
    (height : 124 ≤ logReference n) (large : 3 ≤ cutoff n)
    (choices : ∀ q ∈ ordinarySet (reference n), ∃ w > 0, (terminal q,w) ∈ law q)
    (hit : k∈boxesAt n 0 boundary terminal)
    (he : e∈divisors n terminal k includeEmpty) (C : Cuts n includeEmpty) :
    |(ArithmeticFunction.moebius e:ℝ)*
      foldGroupOn n A B s boundary terminal C e (tailRowsAt n boundary terminal k)
        (witnessedTailColsAt n boundary terminal k includeEmpty)| ≤
      foldedFee (comparisonCost (comparisonAddressSize n)) *
        quotientPrice n A B e (2^k.1) (2^k.2) (1/quotientBase (2^k.1) e) (density n terminal e k) :=
  witnessed_fold_price_on theta hn ha hab hb wide height large choices hit he C Subset.rfl

def contribution (n A B s : ℕ) (terminal : ℕ → ℤ) (k : Cell)
    {includeEmpty : Bool} (C : Cuts n includeEmpty) : ℝ :=
  ∑ e∈divisors n terminal k includeEmpty,(ArithmeticFunction.moebius e:ℝ)*
    foldGroupOn n A B s boundary terminal C e (tailRowsAt n boundary terminal k)
      (witnessedTailColsAt n boundary terminal k includeEmpty)

theorem piece_eq_fold_split {n A B s : ℕ} {terminal : ℕ → ℤ} {k : Cell}
    {includeEmpty : Bool}
    (mono : OccupiedSupport.pairsAt n s boundary terminal ⊆ OccupiedSupport.pairsAt n 0 boundary terminal)
    (large : 3 ≤ cutoff n)
    (choices : ∀ p∈ordinarySet (reference n),∃ w>0,(terminal p,w)∈law p)
    (C : Cuts n includeEmpty)
    (read : ∀ m∈tailRowsAt n boundary terminal k,∀ c∈tailColsAt n boundary terminal k includeEmpty,
      ShiftedActualProjection.coefficientAt n s boundary terminal (m,c) =
        if m.Coprime c ∧ testsAt n s boundary terminal C m c then
          HeadTailCoefficient.signedAxes n m c*(orderWeight n terminal m c).re else 0) :
    pieceAt n A B s boundary terminal k includeEmpty =
      foldGroupOn n A B s boundary terminal C 1 (tailRowsAt n boundary terminal k)
        (witnessedTailColsAt n boundary terminal k includeEmpty)+contribution n A B s terminal k C := by
  rw [piece_eq_witnessed_folds_at mono large choices C read]
  let F := (range (2*2^k.2+1)).filter eligible
  let R := tailRowsAt n boundary terminal k
  let T := witnessedTailColsAt n boundary terminal k includeEmpty
  let f (e : ℕ) := (ArithmeticFunction.moebius e:ℝ)*foldGroupOn n A B s boundary terminal C e R T
  have axisPositive : 0 < 2*(2:ℕ)^k.2 := by positivity
  have one : 1 ∈ F := mem_filter.mpr ⟨mem_range.mpr (by omega),Or.inl rfl⟩
  have restricted : (∑ e∈F.erase 1,f e) = contribution n A B s terminal k C := by
    unfold contribution
    change _ = ∑ e∈divisors n terminal k includeEmpty,f e
    symm
    apply sum_subset (filter_subset _ _)
    intro e he off
    have h : ¬((dividedAxis R e).Nonempty ∧ (dividedAxis T e).Nonempty) :=
      fun live => off (mem_filter.mpr ⟨he,live⟩)
    by_cases rowLive : (dividedAxis R e).Nonempty
    · have empty : dividedAxis T e = ∅ := not_nonempty_iff_eq_empty.mp fun col => h ⟨rowLive,col⟩
      simp [f,foldGroupOn,empty]
    · simp [f,foldGroupOn,not_nonempty_iff_eq_empty.mp rowLive]
  change (∑ e∈F,f e) = _
  rw [←sum_erase_add F f one,restricted]
  simp [f,add_comm,R,T]

/-- The signed, shifted nonidentity part is bounded by the witnessed
quotient body at the same physical radius and reference scale. -/
theorem witnessed_folded_on_ray {n A B : ℕ} {terminal : ℕ → ℤ} {includeEmpty : Bool}
    (theta : Theta4) (hn : 2 ≤ n) (ha : n^2 ≤ A) (hab : A ≤ B) (hb : B ≤ n^2+2*n) (wide : 2 ≤ B-A)
    (height : 846 ≤ logReference n) (large : 3 ≤ cutoff n) (xp : 0 < reference n)
    (choices : ∀ q∈ordinarySet (reference n),∃ w>0,(terminal q,w)∈law q)
    (radius : 0.4949*dyad (height2 n/2) ≤ (halfRadius (B-A):ℝ))
    (T : Finset Cell) (covered : T⊆boxesAt n 0 boundary terminal)
    (chart : Cell → ℕ → Cuts n includeEmpty) :
    let W := shiftWidth (logReference n)
    let J := comparisonCost (comparisonAddressSize n)
    (∑ k∈T,|triangularMean W (fun s => contribution n A B s terminal k (chart k s))|) ≤
      ((halfRadius (B-A):ℝ)/logReference n)*(foldedFee J*body n) := by
  intro W J
  let fee := foldedFee J
  let price (k : Cell) (e : ℕ) :=
    quotientPrice n A B e (2^k.1) (2^k.2) (1/quotientBase (2^k.1) e) (density n terminal e k)
  have W0 : 0 < W := by simp [W,shiftWidth]
  have fee0 : 0 ≤ fee := by unfold fee foldedFee; positivity [J_nonneg n]
  have point (k : Cell) (hk : k∈T) (s : ℕ) :
      |contribution n A B s terminal k (chart k s)| ≤
        fee*∑ e∈divisors n terminal k includeEmpty,price k e := by
    unfold contribution
    rw [mul_sum]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e he =>
      witnessed_fold_price theta hn ha hab hb wide (le_trans (by norm_num) height)
        large choices (covered hk) he (chart k s))
  calc
    _ ≤ ∑ k∈T,fee*∑ e∈divisors n terminal k includeEmpty,price k e :=
      sum_le_sum (fun k hk => abs_mean_le W0 (fun u _ v _ => point k hk (u+v)))
    _ = fee*∑ k∈T,∑ e∈divisors n terminal k includeEmpty,price k e := by rw [mul_sum]
    _ ≤ fee*(((halfRadius (B-A):ℝ)/logReference n)*body n) :=
      mul_le_mul_of_nonneg_left (sum_witnessed_prices xp (le_trans (by norm_num) height)
        large choices T covered radius) fee0
    _ = _ := by ring

#print axioms witnessed_fold_price
#print axioms piece_eq_fold_split
#print axioms witnessed_folded_on_ray

end
end OppermannP2.ShiftedWitnessedFoldPaid
