import OppermannP2.Analytic.AdaptiveFirstMark
import OppermannP2.Analytic.BrunLedger
import OppermannP2.Analytic.BrunD6Budget
import LegendreP2.DyadicSquarefree

/-! Actual spatial error for the first adaptive marked column, at
quarter score 1956 and sieve level 828. -/

namespace OppermannP2.AdaptiveFirstRectangle

open Finset Real LegendreP2 BrunBudget AdaptiveFirstMark
open LegendreP2.BlockSieve (divisor V V_pos)
open HalfTable (halfTableVolume quarterPrefix)
open scoped Classical

noncomputable section

/-- Actual row moduli in bit `r`. -/
def modulusBin (rows : Bool → ℕ → Finset (Finset ℕ)) (r : ℕ) : Finset ℕ :=
  (AdaptiveWindow.moduli (rows true 828)).filter (fun d => d.log2 = r)

/-- Cardinality bounds at scale 2^43. The final fifteen are the adaptive
profile inputs for the certified first column, starting at bit 192. -/
def densityWord (r : ℕ) : ℕ :=
  if r < 192 then fractionWord 623 1000 else
    (#[56628230707,45329347950,35610693898,27350715445,20435281595,
      14756131914,10211368932,6693515952,4096739173,2289465804,
      1119061299,377664768,44687360,1614080,0] : Array ℕ)[r-192]?.getD 0

private def primeDensity : ℕ := fractionWord 1001 (690*47)
private def normWord : ℕ := fractionWord (248*190) 400
private def markWord : ℕ := fractionWord (955-190) 955
private abbrev markCap : ℝ := (765:ℝ)/955

private def powers (r : ℕ) : Powers := ⟨2^(r-178), 2^((r+1)/2-93), 1, unit⟩

private theorem powers_checked : ∀ j : Fin 27, ValidPowers 47 (180+j.val) 47 1956 (powers (180+j.val)) := by
  decide +kernel

private def cellWord (density : ℕ → ℕ) (r : ℕ) : ℕ :=
  if r < 176 then 1 else if r < 180 then 256 else
    BrunD6Budget.word (powers r) primeDensity (if r < 192 then densityWord r else density r)

/-- The full conservative spatial word, using D5 and the unweighted D6 bound. -/
def spatialWordWith (density : ℕ → ℕ) : ℕ :=
  productWord markWord (∑ r ∈ range 207, productWord normWord (cellWord density r))

def spatialWord : ℕ := spatialWordWith densityWord

/-- Kernel replay of the integer error for all modulus bits of this column. -/
theorem spatialWord_eq : spatialWord = 42370982 := by decide +kernel

private theorem mark_box : marks ⊆ Ico (2^47) (2*2^47) := by
  intro p hp
  obtain ⟨_,lo,hi⟩ := (FinePrimeMass.mem_block (by decide : 16 < 760) (by decide : 760 ≤ 768)).mp hp
  have low : ((2^47:ℕ):ℝ) ≤ FinePrimeMass.boundary 760 := by
    unfold FinePrimeMass.boundary
    rw [Nat.cast_pow,Nat.cast_ofNat,←rpow_natCast]
    apply rpow_le_rpow_of_exponent_le (by norm_num)
    norm_num
  have high : FinePrimeMass.boundary 768 = ((2*2^47:ℕ):ℝ) := by
    change (2:ℝ)^((768:ℝ)/16) = _
    rw [show (768:ℝ)/16 =(48:ℕ) by norm_num,rpow_natCast]
    norm_num
  exact mem_Ico.mpr ⟨Nat.cast_le.mp (low.trans lo), Nat.cast_lt.mp (hi.trans_eq high)⟩

private theorem mark_prime {p : ℕ} (hp : p ∈ marks) : p.Prime :=
  ((FinePrimeMass.mem_block (by decide : 16 < 760) (by decide : 760 ≤ 768)).mp hp).1

private theorem prime_count (theta : DyadicPrimeMass.Theta4) :
    (marks.card:ℝ) ≤ value primeDensity*((2^47:ℕ):ℝ) := by
  have subset : marks ⊆ ((Ico (2^47) (2*2^47)).filter Nat.Prime) :=
    fun p hp => mem_filter.mpr ⟨mark_box hp,mark_prime hp⟩
  have raw := dyadic_prime_density theta (by decide : 40 ≤ 47)
  have round := fractionWord_sound 1001 (690*47) (by decide)
  calc
    _ ≤ ((((Ico (2^47) (2*2^47)).filter Nat.Prime).card:ℕ):ℝ) := Nat.cast_le.mpr (card_le_card subset)
    _ ≤ _ := raw
    _ ≤ _ := by
      have r : 1.001/(0.69*(47:ℝ)) ≤ value primeDensity := by
        unfold primeDensity
        norm_num at round ⊢
        exact round
      simpa only [Nat.cast_pow,Nat.cast_ofNat] using mul_le_mul_of_nonneg_right r (by positivity : 0 ≤ (2:ℝ)^47)

private def scaledWeight (p : ℕ) : ℝ := weight p/markCap

private theorem scaled_weight {p : ℕ} (hp : p ∈ marks) : |scaledWeight p| ≤ 1 := by
  have lowP := ((FinePrimeMass.mem_block (by decide : 16 < 760) (by decide : 760 ≤ 768)).mp hp).2.1
  have logp := logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
    (rpow_pos_of_pos (by norm_num : (0:ℝ)<2) _) lowP
  change logb 2 (FinePrimeMass.boundary 760) ≤ logb 2 (p:ℝ) at logp
  rw [FinePrimeMass.boundary,logb_rpow (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)≠1)] at logp
  have lower : 190 ≤ SievePointwise.score p := by
    unfold SievePointwise.score
    norm_num at logp
    linarith only [logp]
  have upper := FineD9.block_score (by decide : 16 < 760) (by decide : 760 ≤ 768) hp
  have nn : 0 ≤ weight p := by unfold weight; norm_num at upper; linarith only [upper]
  unfold scaledWeight
  rw [abs_div,abs_of_nonneg nn,abs_of_pos (by norm_num : 0 < markCap)]
  apply (div_le_one (by norm_num : 0 < markCap)).mpr
  unfold weight
  linarith only [lower]

private theorem scale_rectangle (n A : ℕ) (D : Finset ℕ) :
    halfTentRectangle n A marks D weight AdaptiveWindow.sign =
      markCap*halfTentRectangle n A marks D scaledWeight AdaptiveWindow.sign := by
  unfold halfTentRectangle scaledWeight
  rw [mul_sum]
  apply sum_congr rfl
  intro p _
  rw [mul_sum]
  apply sum_congr rfl
  intro d _
  ring

private theorem swap_rectangle (n A : ℕ) (P D : Finset ℕ) (w c : ℕ → ℝ) :
    halfTentRectangle n A P D w c = halfTentRectangle n A D P c w := by
  unfold halfTentRectangle
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  apply sum_congr rfl
  intro p _
  rw [mul_comm p d,mul_comm (w p) (c d)]

private theorem facts {rows : Bool → ℕ → Finset (Finset ℕ)}
    (brackets : AdaptiveSupport.Brackets (quarterPrefix 190) rows) {d : ℕ}
    (hd : d ∈ AdaptiveWindow.moduli (rows true 828)) : Squarefree d ∧ d < 2^207 := by
  obtain ⟨S,hs,rfl⟩ := mem_image.mp hd
  have src := brackets.supported true 828 S hs
  have prime (p : ℕ) (hp : p∈S) : p.Prime := (HalfTable.mem_quarterPrefix.mp (src.1 hp)).1
  have sq : Squarefree (divisor S) := by
    apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro i hi j hj hdiff
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (prime i hi) (prime j hj)).mpr hdiff)
    · exact fun p hp => (prime p hp).squarefree
  have ppow (p : ℕ) (hp : p∈S) : p^4 ≤ (2:ℕ)^(CompletePrimes.score p) := by
    have h := Nat.lt_size_self (p^4-1)
    have pp : 0 < p^4 := Nat.pow_pos (prime p hp).pos
    unfold CompletePrimes.score
    omega
  have total : (divisor S)^4 ≤ (2:ℕ)^828 := by
    unfold divisor
    rw [←Finset.prod_pow]
    calc
      _ ≤ ∏ p ∈ S, (2:ℕ)^(CompletePrimes.score p) := Finset.prod_le_prod' ppow
      _ = (2:ℕ)^(∑ p ∈ S,CompletePrimes.score p) := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ _ := Nat.pow_le_pow_right (by decide) src.2
  have up : divisor S ≤ 2^207 := by
    rw [show (828:ℕ)=207*4 by decide,pow_mul] at total
    exact (Nat.pow_le_pow_iff_left (by decide : 4≠0)).mp total
  refine ⟨sq,lt_of_le_of_ne up (fun eq => ?_)⟩
  rw [eq,Nat.squarefree_pow_iff (by decide : 2≠1) (by decide : 207≠0)] at sq
  omega

private theorem mod_box {rows : Bool → ℕ → Finset (Finset ℕ)}
    (brackets : AdaptiveSupport.Brackets (quarterPrefix 190) rows) (r : ℕ) :
    modulusBin rows r ⊆ Ico (2^r) (2*2^r) := by
  intro d hd
  obtain ⟨mem,eq⟩ := mem_filter.mp hd
  have nz := (facts brackets mem).1.ne_zero
  have lower := Nat.log2_self_le nz
  have upper := (Nat.log2_lt nz).mp (Nat.lt_succ_self d.log2)
  rw [eq] at lower upper
  rw [pow_succ,mul_comm] at upper
  exact mem_Ico.mpr ⟨lower,upper⟩

private theorem squarefree_count {rows : Bool → ℕ → Finset (Finset ℕ)}
    (brackets : AdaptiveSupport.Brackets (quarterPrefix 190) rows) {r : ℕ} (lo : 180 ≤ r) (hi : r < 192) :
    ((modulusBin rows r).card:ℝ) ≤ value (densityWord r)*((2^r:ℕ):ℝ) := by
  have incl : modulusBin rows r ⊆ ((Ico (2^r) (2*2^r)).filter Squarefree) :=
    fun _ hd => mem_filter.mpr ⟨mod_box brackets r hd,(facts brackets (mem_filter.mp hd).1).1⟩
  have bound := LegendreP2.DyadicSquarefree.squarefree_density (M:=2^r)
    ((by decide : 32768 ≤ 2^180).trans (Nat.pow_le_pow_right (by decide) lo))
  have scalar : (0.623:ℝ) ≤ value (densityWord r) := by
    unfold densityWord
    rw [ite_eq_left hi,show (0.623:ℝ) = 623/1000 by norm_num]
    exact fractionWord_sound 623 1000 (by decide)
  exact (Nat.cast_le.mpr (card_le_card incl)).trans
    (bound.trans (mul_le_mul_of_nonneg_right scalar (Nat.cast_nonneg _)))

set_option exponentiation.threshold 2048 in
private theorem mid_cell {n A r : ℕ} (hn : 1999 ≤ n) (hr : r < 180)
    (height : (2:ℕ)^489 ≤ n^2+2*n)
    (P D : Finset ℕ) (w c : ℕ → ℝ) (pbox : P ⊆ Ico (2^r) (2*2^r))
    (dbox : D ⊆ Ico (2^47) (2*2^47)) (hw : ∀ p ∈ P, |w p| ≤ 1) (hc : ∀ d ∈ D, |c d| ≤ 1) :
    |halfTentRectangle n A P D w c|/sqrt ((n:ℝ)^2+2*n) ≤ value 256 := by
  let X := (n:ℝ)^2+2*n
  let S := sqrt X
  let R : ℝ := halfRadius n
  have xp : 0 < X := by have pos : (0:ℝ)<n := Nat.cast_pos.mpr (by omega); dsimp [X]; positivity
  have sp : 0 < S := sqrt_pos.mpr xp
  have rp : 0 < R := by dsimp [R,halfRadius]; exact Nat.cast_pos.mpr (by omega)
  have s_le : S ≤ 4*R := by
    have num : n+1 ≤ 4*halfRadius n := by unfold halfRadius; omega
    have r : (n:ℝ)+1 ≤ 4*R := by dsimp only [R]; exact_mod_cast num
    have s : S ≤ (n:ℝ)+1 := by
      apply (sqrt_le_left (by positivity)).mpr
      dsimp [X]; nlinarith
    exact s.trans r
  have den : X/4 ≤ R*S := by
    apply (div_le_iff₀ (by norm_num)).mpr
    have sq : S*S = X := mul_self_sqrt xp.le
    have v := mul_le_mul_of_nonneg_right s_le sp.le
    nlinarith only [sq,v]
  have first := BrunLedger.halfTent_D5_quadratic (A:=A) (show 2≤n by omega)
    (by positivity : 0<(2:ℕ)^r) (by decide : 0<(2:ℕ)^47) P D w c pbox dbox hw hc
  let square := ((((2^r:ℕ):ℝ)*((2^47:ℕ):ℝ)))^2
  change |halfTentRectangle n A P D w c| ≤ square/R at first
  change |halfTentRectangle n A P D w c|/S ≤ value 256
  have eq : 4*square = (2:ℝ)^(2*(r+47)+2) := by
    dsimp only [square]
    have castPow (j : ℕ) : ((2^j:ℕ):ℝ) = (2:ℝ)^j := Nat.cast_pow 2 j
    rw [castPow r,castPow 47,←pow_add,←pow_mul,show (4:ℝ)=2^(2:ℕ) by norm_num,←pow_add]
    congr 1
    omega
  have heightR : (2:ℝ)^489≤X := by
    change (2:ℝ)^489 ≤ (n:ℝ)^2+2*n
    exact_mod_cast height
  have scalar : value 256*(2:ℝ)^489 = (2:ℝ)^454 := by norm_num [value,unit]
  calc
    _ ≤ (square/R)/S := div_le_div_of_nonneg_right first sp.le
    _ = square/(R*S) := by rw [div_div]
    _ ≤ square/(X/4) := div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) den
    _ = 4*square/X := by ring
    _ ≤ _ := by
      apply (div_le_iff₀ xp).mpr
      rw [eq]
      exact (pow_le_pow_right₀ (by norm_num) (by omega : 2*(r+47)+2≤454)).trans
        (scalar.symm.le.trans (mul_le_mul_of_nonneg_left heightR (by unfold value; positivity)))

/-- All bit estimates on the actual rectangle. Only the top fifteen
cardinality bounds still need their support-profile replay. -/
theorem spatial_error_with (theta : DyadicPrimeMass.Theta4) {n A : ℕ} (hn : 1999 ≤ n)
    (hA : A=n^2 ∨ A=n*(n+1)) (height : (2:ℕ)^1956 ≤ (n^2+2*n)^4)
    {rows : Bool → ℕ → Finset (Finset ℕ)} (brackets : AdaptiveSupport.Brackets (quarterPrefix 190) rows)
    (density : ℕ → ℕ)
    (counts : ∀ r ∈ Icc 192 206, ((modulusBin rows r).card:ℝ) ≤ value (density r)*((2^r:ℕ):ℝ)) :
    |halfTentRectangle n A marks (AdaptiveWindow.moduli (rows true 828)) weight AdaptiveWindow.sign| ≤
      AdaptiveWords.profileValue (spatialWordWith density) * halfTableVolume n 190 := by
  let D := AdaptiveWindow.moduli (rows true 828)
  let S := sqrt ((n:ℝ)^2+2*n)
  let R (r : ℕ) := halfTentRectangle n A (modulusBin rows r) marks AdaptiveWindow.sign scaledWeight
  have sp : 0 < S := by dsimp [S]; apply sqrt_pos.mpr; have : (0:ℝ)<n := Nat.cast_pos.mpr (by omega); positivity
  have exact_score : (2:ℕ)^(4*489) ≤ (n^2+2*n)^4 := height
  have lo : (2:ℕ)^489 ≤ n^2+2*n := by
    rw [Nat.mul_comm 4 489,pow_mul] at exact_score
    exact (Nat.pow_le_pow_iff_left (by decide : 4≠0)).mp exact_score
  have cells (r : ℕ) (hr : r < 207) : |R r|/S ≤ value (cellWord density r) := by
    unfold cellWord
    by_cases early : r < 176
    · rw [ite_eq_left early]
      exact BrunLedger.early_modulus_cell hn (h:=489) (by omega) exact_score _ _ _ _
        (mod_box brackets _) mark_box (fun d _ => (AdaptiveWindow.abs_sign d).le)
        (fun _ h => scaled_weight h)
    rw [ite_eq_right early]
    by_cases middle : r < 180
    · rw [ite_eq_left middle]
      exact mid_cell hn middle lo _ _ _ _ (mod_box brackets _) mark_box
        (fun d _ => (AdaptiveWindow.abs_sign d).le) (fun _ h => scaled_weight h)
    rw [ite_eq_right middle]
    have r0 : 180≤r := by omega
    have check := powers_checked ⟨r-180,by omega⟩
    dsimp only at check
    rw [show 180+(r-180)=r by omega] at check
    have cd : ((modulusBin rows r).card:ℝ) ≤
        value (if r < 192 then densityWord r else density r)*((2^r:ℕ):ℝ) := by
      split_ifs with rb
      · exact squarefree_count brackets r0 rb
      · exact counts r (mem_Icc.mpr ⟨by omega,by omega⟩)
    exact BrunD6Budget.word_sound hn hA height _ _ _ _ (mod_box brackets _) mark_box
      (fun d _ => (AdaptiveWindow.abs_sign d).le) (fun _ h => scaled_weight h) cd (prime_count theta) check
  have partition : (∑ r ∈ range 207, R r) = halfTentRectangle n A D marks AdaptiveWindow.sign scaledWeight := by
    apply BrunLedger.modulus_partition
    intro d hd
    have h := facts brackets hd
    exact mem_range.mpr ((Nat.log2_lt h.1.ne_zero).mpr h.2)
  have normalize : S ≤ value normWord * halfTableVolume n 190 := by
    have root := ExplicitPrimeEstimates.half_normalization (n:=n) (Z:=190) theta hn (by decide)
    change sqrt (((n^2+2*n:ℕ):ℝ)) ≤ (31:ℝ)/50*190*halfTableVolume n 190 at root
    have rn : (31:ℝ)/50*190 ≤ value normWord := by
      unfold normWord
      rw [show (31:ℝ)/50*190 = ((248*190:ℕ):ℝ)/400 by norm_num]
      exact fractionWord_sound (248*190) 400 (by decide)
    have vol : 0 ≤ halfTableVolume n 190 := by
      unfold halfTableVolume
      exact mul_nonneg (Nat.cast_nonneg _) (V_pos (fun _ hp => (HalfTable.mem_quarterPrefix.mp hp).1)).le
    simpa only [S,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using
      root.trans (mul_le_mul_of_nonneg_right rn vol)
  have norm_cells (r : ℕ) (hr : r ∈ range 207) :
      |R r| ≤ value (productWord normWord (cellWord density r))*halfTableVolume n 190 := by
    have a := (div_le_iff₀ sp).mp (cells r (mem_range.mp hr))
    have pos : 0 ≤ value (cellWord density r) := by unfold value; positivity
    calc
      _ ≤ value (cellWord density r)*S := a
      _ ≤ value (cellWord density r)*(value normWord*halfTableVolume n 190) := mul_le_mul_of_nonneg_left normalize pos
      _ = (value normWord*value (cellWord density r))*halfTableVolume n 190 := by ring
      _ ≤ _ := by
        have vol : 0 ≤ halfTableVolume n 190 := by
          unfold halfTableVolume
          exact mul_nonneg (Nat.cast_nonneg _) (V_pos (fun _ hp => (HalfTable.mem_quarterPrefix.mp hp).1)).le
        exact mul_le_mul_of_nonneg_right (productWord_sound _ _) vol
  have sum_bound : |∑ r ∈ range 207, R r| ≤
      value (∑ r ∈ range 207, productWord normWord (cellWord density r))*halfTableVolume n 190 := by
    apply (abs_sum_le_sum_abs ..).trans
    simpa only [←sum_mul,value,Nat.cast_sum,sum_div] using sum_le_sum norm_cells
  have hmark : markCap ≤ value markWord := fractionWord_sound 765 955 (by decide)
  have vv : 0 ≤ halfTableVolume n 190 := by
    unfold halfTableVolume
    exact mul_nonneg (Nat.cast_nonneg _) (V_pos (fun _ hp => (HalfTable.mem_quarterPrefix.mp hp).1)).le
  have values : AdaptiveWords.profileValue (spatialWordWith density) = value (spatialWordWith density) := by
    simp only [AdaptiveWords.profileValue,value,unit,Nat.cast_pow,Nat.cast_ofNat]
  rw [values]
  change |halfTentRectangle n A marks D weight AdaptiveWindow.sign| ≤ value (spatialWordWith density) * _
  rw [scale_rectangle,swap_rectangle,←partition,abs_mul,abs_of_pos (by norm_num : 0 < markCap)]
  apply (mul_le_mul_of_nonneg_left sum_bound (by norm_num)).trans
  rw [←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ vv
  apply le_trans _ (productWord_sound markWord _)
  exact mul_le_mul_of_nonneg_right hmark (by unfold value; positivity)

theorem spatial_error (theta : DyadicPrimeMass.Theta4) {n A : ℕ} (hn : 1999 ≤ n)
    (hA : A=n^2 ∨ A=n*(n+1)) (height : (2:ℕ)^1956 ≤ (n^2+2*n)^4)
    {rows : Bool → ℕ → Finset (Finset ℕ)} (brackets : AdaptiveSupport.Brackets (quarterPrefix 190) rows)
    (counts : ∀ r ∈ Icc 192 206, ((modulusBin rows r).card:ℝ) ≤ value (densityWord r)*((2^r:ℕ):ℝ)) :
    |halfTentRectangle n A marks (AdaptiveWindow.moduli (rows true 828)) weight AdaptiveWindow.sign| ≤
      AdaptiveWords.profileValue spatialWord * halfTableVolume n 190 :=
  spatial_error_with theta hn hA height brackets densityWord counts

/-- Total first marked cofactor debit after replacing the external spatial
word by the checked conservative word. -/
theorem mark_debit (theta : DyadicPrimeMass.Theta4) {n A : ℕ} (hn : 1999 ≤ n)
    (hA : A=n^2 ∨ A=n*(n+1)) (height : (2:ℕ)^1956 ≤ (n^2+2*n)^4)
    {rows : Bool → ℕ → Finset (Finset ℕ)} (brackets : AdaptiveSupport.Brackets (quarterPrefix 190) rows)
    (relative : AdaptiveSupport.harmonic (rows true 828) - V (quarterPrefix 190) ≤
      V (quarterPrefix 190) * AdaptiveWords.profileValue 69165974158)
    (counts : ∀ r ∈ Icc 192 206, ((modulusBin rows r).card:ℝ) ≤ value (densityWord r)*((2^r:ℕ):ℝ)) :
    (HalfTable.scale:ℝ) * ∑ p ∈ marks, max 0 ((955:ℝ)-SievePointwise.score p) *
      SieveMass.cofactorMass n A p (DyadicPrimeMass.boundary 190) ≤
      (74478929343:ℝ)*955*halfTableVolume n 190 := by
  have word := AdaptiveFirstMark.cofactor_word theta n A spatialWord brackets relative
    (spatial_error theta hn hA height brackets counts)
  rw [spatialWord_eq,show (74436558361+42370982:ℕ)=74478929343 by decide] at word
  exact word

end
end OppermannP2.AdaptiveFirstRectangle
