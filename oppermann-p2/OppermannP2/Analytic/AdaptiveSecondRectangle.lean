import OppermannP2.Analytic.AdaptiveMarkedHarmonic
import OppermannP2.Analytic.BrunLedger
import OppermannP2.Analytic.BrunD6Budget
import LegendreP2.DyadicSquarefree

/-! The D5/D6 spatial cost for the second marked column. Only the ordinary
support bounds at the last fifteen modulus bins enter this certificate. -/

namespace OppermannP2.AdaptiveSecondRectangle

open Finset Real LegendreP2 BrunBudget
open LegendreP2.BlockSieve (divisor V V_pos)
open LegendreP2.DyadicPrimeMass (Theta4)
open AdaptiveFirstMark (weight)
open AdaptiveWords (profileValue)
open HalfTable (halfTableVolume quarterPrefix)
open private AdaptiveSupport.squarefree_divisor from OppermannP2.Analytic.AdaptiveSupport

set_option exponentiation.threshold 2048

noncomputable section

abbrev marks := FinePrimeMass.block 768 784

/-- Actual adaptive moduli in binary bin `r` at a supplied sieve level. -/
def modulusBin (rows : Bool → ℕ → Finset (Finset ℕ)) (j r : ℕ) : Finset ℕ :=
  (AdaptiveWindow.moduli (rows true j)).filter (fun d => d.log2 = r)

private theorem modulus_facts {rows : Bool → ℕ → Finset (Finset ℕ)}
    (brackets : AdaptiveSupport.Brackets (quarterPrefix 190) rows) {j q d : ℕ} (jq : j ≤ 4*q)
    (hq : 2 ≤ q) (hd : d ∈ AdaptiveWindow.moduli (rows true j)) : Squarefree d ∧ d < 2^q := by
  obtain ⟨S,hs,rfl⟩ := mem_image.mp hd
  have src := brackets.supported true j S hs
  have prime (p : ℕ) (hp : p∈S) : p.Prime := (HalfTable.mem_quarterPrefix.mp (src.1 hp)).1
  have sq : Squarefree (divisor S) := AdaptiveSupport.squarefree_divisor prime
  have ppow (p : ℕ) (hp : p∈S) : p^4 ≤ (2:ℕ)^(CompletePrimes.score p) := by
    have h := Nat.lt_size_self (p^4-1)
    have pp : 0 < p^4 := Nat.pow_pos (prime p hp).pos
    unfold CompletePrimes.score
    omega
  have total : (divisor S)^4 ≤ (2:ℕ)^(4*q) := by
    unfold divisor
    rw [←Finset.prod_pow]
    calc
      _ ≤ ∏ p ∈ S, (2:ℕ)^(CompletePrimes.score p) := Finset.prod_le_prod (fun _ hp => ppow _ hp)
      _ = (2:ℕ)^(∑ p ∈ S,CompletePrimes.score p) := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (src.2.trans jq)
  have up : divisor S ≤ 2^q := by
    rw [Nat.mul_comm 4 q, pow_mul] at total
    exact (Nat.pow_le_pow_iff_left (by decide : 4≠0)).mp total
  refine ⟨sq,lt_of_le_of_ne up (fun eq => ?_)⟩
  rw [eq,Nat.squarefree_pow_iff (by decide : 2≠1) (by omega : q≠0)] at sq
  omega

/-- The ordinary profile can price this bin using its exact power-of-two box. -/
theorem modulus_box {rows : Bool → ℕ → Finset (Finset ℕ)}
    (brackets : AdaptiveSupport.Brackets (quarterPrefix 190) rows) {j r : ℕ} :
    modulusBin rows j r ⊆ Ico (2^r) (2*2^r) := by
  intro d hd
  obtain ⟨mem,eq⟩ := mem_filter.mp hd
  have nz := (modulus_facts brackets (show j ≤ 4*(j+2) by omega) (by omega) mem).1.ne_zero
  have lower := Nat.log2_self_le nz
  have upper := (Nat.log2_lt nz).mp (Nat.lt_succ_self d.log2)
  rw [eq] at lower upper
  rw [pow_succ,mul_comm] at upper
  exact mem_Ico.mpr ⟨lower,upper⟩

private theorem fixed_boundary (j : ℕ) : FinePrimeMass.boundary (16*j) = ((2^j:ℕ):ℝ) := by
  unfold FinePrimeMass.boundary
  push_cast
  rw [show (16 * (j:ℝ)) / 16 = j by ring, rpow_natCast]

private theorem mark_box : marks ⊆ Ico (2^48) (2*2^48) := by
  intro p hp
  obtain ⟨_,lo,hi⟩ := (FinePrimeMass.mem_block (by decide : 16 < 768) (by decide : 768 ≤ 784)).mp hp
  rw [show (768:ℕ)=16*48 by decide, fixed_boundary] at lo
  rw [show (784:ℕ)=16*49 by decide, fixed_boundary,
    show (2^49:ℕ)=2*2^48 by decide] at hi
  exact mem_Ico.mpr ⟨Nat.cast_le.mp lo,Nat.cast_lt.mp hi⟩

private def squarefreeWord : ℕ := fractionWord 623 1000
private def primeWord : ℕ := fractionWord 1001 (690*48)
private def normWord : ℕ := fractionWord (248*190) 400
private def markWord : ℕ := fractionWord 763 955
private abbrev markCap : ℝ := (763:ℝ)/955
private def scaledWeight (p : ℕ) : ℝ := weight p/markCap

private theorem prime_count (theta : Theta4) :
    (marks.card:ℝ) ≤ value primeWord*((2^48:ℕ):ℝ) := by
  have subset : marks ⊆ ((Ico (2^48) (2*2^48)).filter Nat.Prime) := by
    intro p hp
    exact mem_filter.mpr ⟨mark_box hp,
      ((FinePrimeMass.mem_block (by decide : 16 < 768) (by decide : 768 ≤ 784)).mp hp).1⟩
  have raw := dyadic_prime_density theta (by decide : 40 ≤ 48)
  have round := fractionWord_sound 1001 (690*48) (by decide)
  calc
    _ ≤ ((((Ico (2^48) (2*2^48)).filter Nat.Prime).card:ℕ):ℝ) := Nat.cast_le.mpr (card_le_card subset)
    _ ≤ _ := raw
    _ ≤ _ := by
      have r : 1.001/(0.69*(48:ℝ)) ≤ value primeWord := by
        unfold primeWord
        norm_num at round ⊢
        exact round
      simpa only [Nat.cast_pow,Nat.cast_ofNat] using mul_le_mul_of_nonneg_right r (by positivity : 0 ≤ (2:ℝ)^48)

private theorem scaled_weight {p : ℕ} (hp : p ∈ marks) : |scaledWeight p| ≤ 1 := by
  have pLo := (mem_Ico.mp (mark_box hp)).1
  have low : (2:ℝ)^48 ≤ (p:ℝ) := by exact_mod_cast pLo
  have logp := logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) low
  rw [← rpow_natCast, logb_rpow (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)≠1)] at logp
  have lower : 192 ≤ SievePointwise.score p := by
    unfold SievePointwise.score
    norm_num at logp
    linarith only [logp]
  have upper := FineD9.block_score (by decide : 16 < 768) (by decide : 768 ≤ 784) hp
  have nn : 0 ≤ weight p := by unfold weight; norm_num at upper; linarith only [upper]
  unfold scaledWeight
  rw [abs_div,abs_of_nonneg nn,abs_of_pos (by norm_num : 0 < markCap)]
  apply (div_le_one (by norm_num : 0 < markCap)).mpr
  unfold weight
  linarith only [lower]

private theorem squarefree_count {rows : Bool → ℕ → Finset (Finset ℕ)}
    (brackets : AdaptiveSupport.Brackets (quarterPrefix 190) rows) {r : ℕ} (lo : 179 ≤ r) :
    ((modulusBin rows 832 r).card:ℝ) ≤ value squarefreeWord*((2^r:ℕ):ℝ) := by
  have incl : modulusBin rows 832 r ⊆ ((Ico (2^r) (2*2^r)).filter Squarefree) :=
    fun _ hd => mem_filter.mpr ⟨modulus_box brackets hd,
      (modulus_facts brackets (by decide : 832 ≤ 4*208) (by decide) (mem_filter.mp hd).1).1⟩
  have bound := LegendreP2.DyadicSquarefree.squarefree_density (M:=2^r)
    ((by decide : 32768 ≤ 2^179).trans (Nat.pow_le_pow_right (by decide) lo))
  have scalar : (0.623:ℝ) ≤ value squarefreeWord := by
    unfold squarefreeWord
    rw [show (0.623:ℝ) = 623/1000 by norm_num]
    exact fractionWord_sound 623 1000 (by decide)
  exact (Nat.cast_le.mpr (card_le_card incl)).trans
    (bound.trans (mul_le_mul_of_nonneg_right scalar (Nat.cast_nonneg _)))

private def d5Word (i r : ℕ) : ℕ := 2^(45+2*(r+i)-489)

/-- Density-free D5 at this height, at denominator 2^43. -/
private theorem d5_sound {n A i r : ℕ} (hn : 1999 ≤ n) (height : (2:ℕ)^489 ≤ n^2+2*n)
    (M B : Finset ℕ) (w c : ℕ → ℝ)
    (mbox : M ⊆ Ico (2^r) (2*2^r)) (bbox : B ⊆ Ico (2^i) (2*2^i))
    (mw : ∀ m ∈ M, |w m| ≤ 1) (bc : ∀ p ∈ B, |c p| ≤ 1) :
    |halfTentRectangle n A M B w c|/sqrt ((n:ℝ)^2+2*n) ≤ value (d5Word i r) := by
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
    (by positivity : 0<(2:ℕ)^r) (by positivity : 0<(2:ℕ)^i) M B w c mbox bbox mw bc
  let square := ((((2^r:ℕ):ℝ)*((2^i:ℕ):ℝ)))^2
  change |halfTentRectangle n A M B w c| ≤ square/R at first
  change |halfTentRectangle n A M B w c|/S ≤ value (d5Word i r)
  have eq : (2:ℝ)^43 * (4*square) = (2:ℝ)^(45+2*(r+i)) := by
    dsimp only [square]
    simp only [Nat.cast_pow, Nat.cast_ofNat, ←pow_add, ←pow_mul]
    rw [show (4:ℝ)=2^(2:ℕ) by norm_num, ←pow_add, ←pow_add]
    congr 1
    omega
  have heightR : (2:ℝ)^489≤X := by
    change (2:ℝ)^489 ≤ (n:ℝ)^2+2*n
    exact_mod_cast height
  calc
    _ ≤ (square/R)/S := div_le_div_of_nonneg_right first sp.le
    _ = square/(R*S) := by rw [div_div]
    _ ≤ square/(X/4) := div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) den
    _ = 4*square/X := by ring
    _ ≤ _ := by
      unfold value
      apply (div_le_div_iff₀ xp (by positivity)).mpr
      simp only [unit,Nat.cast_pow,Nat.cast_ofNat,d5Word,mul_comm (4*square)]
      rw [eq]
      apply le_trans _ (mul_le_mul_of_nonneg_left heightR (by positivity))
      rw [←pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)

private def powers (r : ℕ) : Powers := ⟨2^(r-177), 2^((r+1)/2-92), 1, unit⟩

private theorem powers_checked : ∀ v : Fin 29, ValidPowers 48 (179+v.val) 48 1956 (powers (179+v.val)) := by
  decide +kernel

private def cellWord (density : ℕ → ℕ) (r : ℕ) : ℕ :=
  if r < 179 then d5Word 48 r else
    BrunD6Budget.word (powers r) primeWord (if r < 193 then squarefreeWord else density r)

/-- Rounded spatial debit at denominator 2^43, from the supplied ordinary
profile words of modulus bits 193 through 207. -/
def spatialWord (density : ℕ → ℕ) : ℕ :=
  productWord markWord (∑ r ∈ range 208, productWord normWord (cellWord density r))

/-- Ordinary profile words used by the replay at j=832, in ascending r. -/
def densityWord (r : ℕ) : ℕ :=
  (#[53971810732,43204122231,33940913875,26067066645,19474735877,
     14061469970,9730314467,6378421208,3904288597,2182121079,
     1066593480,424373529,121803070,17864172,0] : Array ℕ)[r-193]?.getD 0

/-- Certified D5/D6 bound for the actual translated half rectangle. -/
theorem spatial_error (theta : Theta4) {n A : ℕ} (hn : 1999 ≤ n)
    (hA : A=n^2 ∨ A=n*(n+1)) (height : (2:ℕ)^1956 ≤ (n^2+2*n)^4)
    {rows : Bool → ℕ → Finset (Finset ℕ)} (brackets : AdaptiveSupport.Brackets (quarterPrefix 190) rows)
    (density : ℕ → ℕ)
    (counts : ∀ r ∈ Icc 193 207, ((modulusBin rows 832 r).card:ℝ) ≤ value (density r)*((2^r:ℕ):ℝ)) :
    |halfTentRectangle n A marks (AdaptiveWindow.moduli (rows true 832)) weight AdaptiveWindow.sign| ≤
      profileValue (spatialWord density) * halfTableVolume n 190 := by
  let D := AdaptiveWindow.moduli (rows true 832)
  let S := sqrt ((n:ℝ)^2+2*n)
  let W := halfTableVolume n 190
  let R (r : ℕ) := halfTentRectangle n A (modulusBin rows 832 r) marks AdaptiveWindow.sign scaledWeight
  have sp : 0 < S := by dsimp [S]; apply sqrt_pos.mpr; have : (0:ℝ)<n := Nat.cast_pos.mpr (by omega); positivity
  have exact_score : (2:ℕ)^(4*489) ≤ (n^2+2*n)^4 := height
  have lo : (2:ℕ)^489 ≤ n^2+2*n := by
    rw [Nat.mul_comm 4 489,pow_mul] at exact_score
    exact (Nat.pow_le_pow_iff_left (by decide : 4≠0)).mp exact_score
  have cells (r : ℕ) (hr : r < 208) : |R r|/S ≤ value (cellWord density r) := by
    unfold cellWord
    by_cases early : r < 179
    · rw [ite_eq_left early]
      exact d5_sound hn lo _ _ _ _ (modulus_box brackets) mark_box
        (fun d _ => (AdaptiveWindow.abs_sign d).le) (fun _ h => scaled_weight h)
    rw [ite_eq_right early]
    have check := powers_checked ⟨r-179,by omega⟩
    dsimp only at check
    rw [show 179+(r-179)=r by omega] at check
    have cd : ((modulusBin rows 832 r).card:ℝ) ≤
        value (if r < 193 then squarefreeWord else density r)*((2^r:ℕ):ℝ) := by
      split_ifs with rb
      · exact squarefree_count brackets (by omega)
      · exact counts r (mem_Icc.mpr ⟨by omega,by omega⟩)
    exact BrunD6Budget.word_sound hn hA height _ _ _ _ (modulus_box brackets) mark_box
      (fun d _ => (AdaptiveWindow.abs_sign d).le) (fun _ h => scaled_weight h) cd (prime_count theta) check
  have partition : (∑ r ∈ range 208, R r) = halfTentRectangle n A D marks AdaptiveWindow.sign scaledWeight := by
    apply BrunLedger.modulus_partition
    intro d hd
    have h := modulus_facts brackets (by decide : 832 ≤ 4*208) (by decide) hd
    exact mem_range.mpr ((Nat.log2_lt h.1.ne_zero).mpr h.2)
  have vol : 0 ≤ W := by
    unfold W halfTableVolume
    exact mul_nonneg (Nat.cast_nonneg _) (V_pos (fun _ hp => (HalfTable.mem_quarterPrefix.mp hp).1)).le
  have normalize : S ≤ value normWord * W := by
    have root := ExplicitPrimeEstimates.half_normalization (n:=n) (Z:=190) theta hn (by decide)
    change sqrt (((n^2+2*n:ℕ):ℝ)) ≤ (31:ℝ)/50*190*halfTableVolume n 190 at root
    have rn : (31:ℝ)/50*190 ≤ value normWord := by
      unfold normWord
      rw [show (31:ℝ)/50*190 = ((248*190:ℕ):ℝ)/400 by norm_num]
      exact fractionWord_sound (248*190) 400 (by decide)
    simpa only [S,W,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using
      root.trans (mul_le_mul_of_nonneg_right rn vol)
  have norm_cells (r : ℕ) (hr : r ∈ range 208) :
      |R r| ≤ value (productWord normWord (cellWord density r))*W := by
    have a := (div_le_iff₀ sp).mp (cells r (mem_range.mp hr))
    have pos : 0 ≤ value (cellWord density r) := by unfold value; positivity
    calc
      _ ≤ value (cellWord density r)*S := a
      _ ≤ value (cellWord density r)*(value normWord*W) := mul_le_mul_of_nonneg_left normalize pos
      _ = (value normWord*value (cellWord density r))*W := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (productWord_sound _ _) vol
  have sum_bound : |∑ r ∈ range 208, R r| ≤
      value (∑ r ∈ range 208, productWord normWord (cellWord density r))*W := by
    apply (abs_sum_le_sum_abs ..).trans
    simpa only [←sum_mul,value,Nat.cast_sum,sum_div] using sum_le_sum norm_cells
  have convert : halfTentRectangle n A marks D weight AdaptiveWindow.sign =
      markCap*halfTentRectangle n A D marks AdaptiveWindow.sign scaledWeight := by
    unfold halfTentRectangle scaledWeight
    rw [sum_comm, mul_sum]
    apply sum_congr rfl
    intro d _
    rw [mul_sum]
    apply sum_congr rfl
    intro p _
    rw [mul_comm p d]
    ring
  have hmark : markCap ≤ value markWord := fractionWord_sound 763 955 (by decide)
  have values : profileValue (spatialWord density) = value (spatialWord density) := by
    simp only [profileValue,value,unit,Nat.cast_pow,Nat.cast_ofNat]
  rw [values]
  change |_| ≤ value (spatialWord density)*W
  rw [convert, ←partition, abs_mul, abs_of_pos (by norm_num : 0 < markCap)]
  apply (mul_le_mul_of_nonneg_left sum_bound (by norm_num)).trans
  rw [←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ vol
  apply le_trans _ (productWord_sound markWord _)
  exact mul_le_mul_of_nonneg_right hmark (by unfold value; positivity)

/-- The ordinary support and the checked D6 constant give this spatial word. -/
theorem second_spatial_word : spatialWord densityWord = 205611607 := by decide +kernel

/-- The second complete marked debit given its relative and ordinary
support certificates. -/
theorem second_mark_debit (theta : Theta4) {n A : ℕ} (hn : 1999 ≤ n)
    (hA : A=n^2 ∨ A=n*(n+1)) (height : (2:ℕ)^1956 ≤ (n^2+2*n)^4)
    {rows : Bool → ℕ → Finset (Finset ℕ)} (brackets : AdaptiveSupport.Brackets (quarterPrefix 190) rows)
    (relative : AdaptiveSupport.harmonic (rows true 832) - V (quarterPrefix 190) ≤
      V (quarterPrefix 190) * profileValue 65625966020)
    (counts : ∀ r ∈ Icc 193 207, ((modulusBin rows 832 r).card:ℝ) ≤ value (densityWord r)*((2^r:ℕ):ℝ)) :
    AdaptiveFirstLedger.MarkBlockBound n A 768 784 145958387798 := by
  have rect := spatial_error theta hn hA height brackets densityWord counts
  have bound := AdaptiveMarkedHarmonic.second_cofactor_word theta n A brackets relative rect
  rw [second_spatial_word, show (145752776191+205611607:ℕ) = 145958387798 by decide] at bound
  exact bound

end
end OppermannP2.AdaptiveSecondRectangle
