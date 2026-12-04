import OppermannP2.Analytic.D9TerminalSpatial1837

/-! Spatial rectangles for a general terminal D9 anchor. -/

namespace OppermannP2.D9Terminal

open Finset Real BrunBudget FineD9 HighMarkedRosser
open SievePointwise (score)
open LegendreP2.DyadicPrimeMass (Theta4 boundary)
open HalfTable (halfTableVolume quarterPrefix)
open BrunMarkedAdapter (sieveSign sieveSign_abs_le)
open BrunRectangle (ordinary_lag_budgets prime_lag_budgets)
open BrunLag (originalPositive)
open D9TerminalFirst (RectangleChoice primeDensityWord)
open private D9TerminalFirst.swap D9TerminalFirst.nonnegative from OppermannP2.Analytic.D9TerminalSpatial1837
open private BrunMarkedAdapter.rescale_prime_axis from OppermannP2.Analytic.BrunMarkedAdapter

noncomputable section

set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 1200000
attribute [local irreducible] upperModuli

structure Anchor where
  height : ℕ
  cutoff : ℕ
  mark : ℕ

def Anchor.bits (a : Anchor) : Finset ℕ := Ico (a.cutoff/4) ((a.mark+3)/4-21)

def firstBit (a : Anchor) (i : ℕ) : ℕ := BrunLedger.firstModulusBit a.height i

def lastBit (j : ℕ) : ℕ := (j+3)/4-3

def primesInBit (a : Anchor) (i : ℕ) : Finset ℕ :=
  FinePrimeMass.block (markedBitLo a.cutoff i) (markedBitHi a.mark i)

def moduliInBit (a : Anchor) (j r : ℕ) : Finset ℕ :=
  (upperModuli a.cutoff j).filter (fun d => d.log2 = r)

def modulusDensityWord (a : Anchor) (i : ℕ) : ℕ :=
  if 15 ≤ firstBit a i then fractionWord 623 1000 else unit

def markWord (a : Anchor) (i : ℕ) : ℕ := fractionWord (a.mark-max a.cutoff (4*i)) a.mark

def normalizationWord (a : Anchor) : ℕ := fractionWord (248*a.cutoff) 400

def earlyWord (a : Anchor) : ℕ := if a.height%2=0 then 2 else 1

variable {a : Anchor} {j : ℕ}

private theorem decay_shift_le {u H : ℕ} :
    heightDecay (4*(u+1)) (4*H) ≤ heightDecay (4*u) (4*H)*2 := by
  have shift (x : ℝ) : binaryPower (x+1)=binaryPower x*2 := by
    unfold binaryPower
    rw [Real.rpow_add (by norm_num : (0:ℝ)<2),Real.rpow_one]
  unfold heightDecay
  rw [← shift]
  unfold binaryPower
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  linarith

/-- The last D5 bit needs one additional factor of two at an even anchor. -/
theorem early_cell {n A r i H : ℕ} (hn : 1999 ≤ n) (height : a.height ≤ H)
    (early : r < firstBit a i) (score : (2:ℕ)^(4*H) ≤ (n^2+2*n)^4)
    (M B : Finset ℕ) (w c : ℕ → ℝ)
    (mbox : M ⊆ Ico (2^r) (2*2^r)) (bbox : B ⊆ Ico (2^i) (2*2^i))
    (mw : ∀ m ∈ M, |w m| ≤ 1) (bc : ∀ d ∈ B, |c d| ≤ 1) :
    |halfTentRectangle n A M B w c|/sqrt ((n:ℝ)^2+2*n) ≤
      heightDecay (4*a.height) (4*H)*value (earlyWord a) := by
  have exp : 43+2*(r+i)+2 ≤ 2*(a.height/2)+1 := by
    unfold firstBit BrunLedger.firstModulusBit at early
    omega
  unfold earlyWord
  split
  next even =>
    have allowed : 43+2*(r+i)+2 ≤ a.height+1 := by omega
    by_cases later : a.height+1 ≤ H
    · have old := BrunLedger.early_modulus_cell_height (A:=A) hn later allowed score M B w c mbox bbox mw bc
      refine old.trans ((mul_le_mul_of_nonneg_right decay_shift_le (D9TerminalFirst.nonnegative 1)).trans_eq ?_)
      rw [show value 2 = 2*value 1 by norm_num [value]]
      ring
    · have same : H=a.height := by omega
      subst H
      have old := BrunLedger.early_modulus_cell_of_power (A:=A) (e:=1) hn allowed score M B w c mbox bbox mw bc
      simpa [heightDecay,binaryPower] using old
  next odd =>
    exact BrunLedger.early_modulus_cell_height hn height (by omega) score M B w c mbox bbox mw bc

def boxPriceWord (a : Anchor) (c : RectangleChoice) (i : ℕ) : ℕ :=
  let ρ := if c.onPrime then primeDensityWord i else modulusDensityWord a i
  let τ := if c.onPrime then modulusDensityWord a i else primeDensityWord i
  if c.differenced then
    markedRectangleWord c.powers
      (if c.onPrime then primePositiveWord c.shift else ordinaryPositiveWord)
      (if c.onPrime then primeNegativeWord c.shift c.lagWord else ordinaryNegativeWord) ρ τ
  else BrunD6Budget.word c.powers ρ τ

def spatialWord (a : Anchor) (c : RectangleChoice) (i : ℕ) : ℕ :=
  productWord (markWord a i)
    (firstBit a i*productWord (normalizationWord a) (earlyWord a) + c.factor*productWord (normalizationWord a) (boxPriceWord a c i))

def valid (a : Anchor) (c : RectangleChoice) (i j : ℕ) : Prop :=
  let p := if c.onPrime then i else lastBit j
  let t := if c.onPrime then lastBit j else i
  9 ≤ j ∧ firstBit a i ≤ lastBit j ∧
    if c.differenced then
      ValidPowers p t c.shift (4*a.height) c.powers ∧ 1 ≤ c.shift ∧ c.shift ≤ p ∧ c.shift ≤ 4096 ∧
        (if c.onPrime then PowerWord (-(c.shift:ℤ)) 8 c.lagWord else c.shift ≤ firstBit a i)
    else ValidPowers p t p (4*a.height) c.powers

instance (a : Anchor) (c : RectangleChoice) (i j : ℕ) : Decidable (valid a c i j) := by
  unfold valid
  infer_instance

private theorem prime_mem {i p : ℕ} (wide : 160 ≤ a.cutoff) (hi : i∈a.bits) (hp : p∈primesInBit a i) :
    p.Prime ∧ FinePrimeMass.boundary (markedBitLo a.cutoff i) ≤ p ∧
      (p:ℝ) < FinePrimeMass.boundary (markedBitHi a.mark i) := by
  have lift := mem_Ico.mp hi
  change a.cutoff/4 ≤ i ∧ i < (a.mark+3)/4-21 at lift
  have cutoff : 40 ≤ a.cutoff/4 := by omega
  exact (FinePrimeMass.mem_block (by unfold markedBitLo; omega)
    (by unfold markedBitLo markedBitHi; omega)).mp hp

private theorem prime_box {i : ℕ} (wide : 160 ≤ a.cutoff) (hi : i∈a.bits) : primesInBit a i ⊆ Ico (2^i) (2*2^i) := by
  intro p hp
  obtain ⟨_,lo,up⟩ := prime_mem wide hi hp
  have endpoint (k : ℕ) : FinePrimeMass.boundary (16*k) = (2:ℝ)^k := by
    rw [FinePrimeMass.boundary,← rpow_natCast]
    congr 1
    push_cast
    ring
  have mono : Monotone FinePrimeMass.boundary := by
    intro a b h
    unfold FinePrimeMass.boundary
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by norm_num))
  have left : (2:ℝ)^i ≤ p := by
    rw [←endpoint]
    exact (mono (le_max_right _ _)).trans lo
  have right : (p:ℝ) < 2*2^i := by
    rw [mul_comm,←pow_succ,←endpoint]
    exact up.trans_le (mono (min_le_right _ _))
  exact mem_Ico.mpr ⟨by exact_mod_cast left,by exact_mod_cast right⟩

private theorem modulus_box (r : ℕ) : moduliInBit a j r ⊆ Ico (2^r) (2*2^r) := by
  intro d hd
  obtain ⟨support,hr⟩ := mem_filter.mp hd
  have pos := (HighMarkedRosser.squarefree support).ne_zero
  rw [← hr]
  exact mem_Ico.mpr ⟨Nat.log2_self_le pos, by simpa [pow_succ,mul_comm] using (@Nat.lt_log2_self d)⟩

private theorem covers {d : ℕ} (valid : 9 ≤ j) (hd : d ∈ upperModuli a.cutoff j) :
    d.log2 ∈ Icc 0 (lastBit j) := by
  have cap : d < 2^(lastBit j+1) := HighMarkedRosser.modulus_limit valid hd
  have low := Nat.log2_self_le (HighMarkedRosser.squarefree hd).ne_zero
  have hlog := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp (low.trans_lt cap)
  exact mem_Icc.mpr ⟨Nat.zero_le _,by omega⟩

private theorem prime_count (theta : Theta4) (wide : 160 ≤ a.cutoff) {i : ℕ} (hi : i∈a.bits) :
    ((primesInBit a i).card:ℝ) ≤ value (primeDensityWord i)*((2^i:ℕ):ℝ) := by
  have incl : primesInBit a i ⊆ ((Ico (2^i) (2*2^i)).filter Nat.Prime) :=
    fun p hp => mem_filter.mpr ⟨prime_box wide hi hp,(prime_mem wide hi hp).1⟩
  have ib : a.cutoff/4 ≤ i := (mem_Ico.mp hi).1
  refine (Nat.cast_le.mpr (card_le_card incl)).trans ?_
  have ibound : (40:ℕ) ≤ i := by omega
  have density := dyadic_prime_density theta ibound
  rw [Nat.cast_pow,Nat.cast_ofNat]
  refine density.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have h := fractionWord_sound 1001 (690*i) (by omega)
  unfold primeDensityWord
  push_cast at h
  convert h using 1
  ring

private theorem modulus_count {i r : ℕ} (hr : firstBit a i ≤ r) :
    ((moduliInBit a j r).card:ℝ) ≤ value (modulusDensityWord a i)*((2^r:ℕ):ℝ) := by
  unfold modulusDensityWord
  split
  next h =>
    have incl : moduliInBit a j r ⊆ ((Ico (2^r) (2*2^r)).filter Squarefree) :=
      fun d hd => mem_filter.mpr
        ⟨modulus_box r hd,HighMarkedRosser.squarefree (mem_filter.mp hd).1⟩
    have size : 32768 ≤ (2:ℕ)^r :=
      (show 32768=(2:ℕ)^15 by decide) ▸
        (pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) (h.trans hr))
    refine (Nat.cast_le.mpr (card_le_card incl)).trans
      ((LegendreP2.DyadicSquarefree.squarefree_density size).trans ?_)
    apply mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [show (0.623:ℝ)=623/1000 by norm_num]
    exact fractionWord_sound 623 1000 (by decide)
  next =>
    rw [show value unit=1 by norm_num [value,unit],one_mul]
    exact_mod_cast (card_le_card (modulus_box r)).trans (by simp [two_mul])

private theorem mark_sub_pos {i : ℕ} (hi : i∈a.bits) : max a.cutoff (4*i) < a.mark := by
  obtain ⟨lower,upper⟩ := mem_Ico.mp hi
  change a.cutoff/4 ≤ i at lower
  change i < (a.mark+3)/4-21 at upper
  omega

private theorem mark_word_pos {i : ℕ} (hi : i∈a.bits) : 0 < value (markWord a i) := by
  have h : 0 < a.mark-max a.cutoff (4*i) := Nat.sub_pos_of_lt (mark_sub_pos hi)
  have y : 0 < a.mark := (Nat.zero_le _).trans_lt (mark_sub_pos hi)
  exact (div_pos (Nat.cast_pos.mpr h) (Nat.cast_pos.mpr y)).trans_le
    (fractionWord_sound _ _ y)

private theorem weight_le {i p : ℕ} (wide : 160 ≤ a.cutoff) (hi : i∈a.bits) (hp : p∈primesInBit a i) :
    0 ≤ weight a.mark p ∧ weight a.mark p ≤ value (markWord a i) := by
  have h := (prime_mem wide hi hp).2.1
  have lb : (0:ℝ) < log 2 := log_pos (by norm_num)
  have hlog := Real.log_le_log (by unfold FinePrimeMass.boundary; positivity) h
  rw [FinePrimeMass.boundary_log] at hlog
  have m : ((max a.cutoff (4*i):ℕ):ℝ) ≤ score p := by
    have cast : ((markedBitLo a.cutoff i:ℕ):ℝ) = 4*(max a.cutoff (4*i):ℕ) := by
      have ids : markedBitLo a.cutoff i = 4*max a.cutoff (4*i) := by unfold markedBitLo; omega
      exact_mod_cast ids
    rw [cast] at hlog
    have q := (le_div_iff₀ lb).mpr hlog
    unfold score Real.logb
    linarith
  have top := mark_sub_pos hi
  have slope : ((max a.cutoff (4*i):ℕ):ℝ) ≤ a.mark := by exact_mod_cast top.le
  have y : 0 < a.mark := (Nat.zero_le _).trans_lt top
  refine ⟨by unfold weight; positivity,?_⟩
  unfold weight markWord
  have bound := fractionWord_sound (a.mark-max a.cutoff (4*i)) a.mark y
  rw [Nat.cast_sub top.le] at bound
  exact (div_le_div_of_nonneg_right (max_le (sub_nonneg.mpr slope) (sub_le_sub_left m _)) (Nat.cast_nonneg _)).trans bound

private def unitWeight (a : Anchor) (i p : ℕ) : ℝ := weight a.mark p / value (markWord a i)

private theorem unitWeight_abs {i p : ℕ} (wide : 160 ≤ a.cutoff) (hi : i∈a.bits) (hp : p∈primesInBit a i) :
    |unitWeight a i p| ≤ 1 := by
  have w := weight_le wide hi hp
  have v := mark_word_pos hi
  unfold unitWeight
  rw [abs_of_nonneg (div_nonneg w.1 v.le),div_le_one v]
  exact w.2

private def cellCost (a : Anchor) (j n A i r : ℕ) : ℝ :=
  |halfTentRectangle n A (moduliInBit a j r) (primesInBit a i) sieveSign (unitWeight a i)| /
    sqrt ((n:ℝ)^2+2*n)

private def axisRho (a : Anchor) (onPrime : Bool) (i : ℕ) : ℕ :=
  if onPrime then primeDensityWord i else modulusDensityWord a i

private def axisTau (a : Anchor) (onPrime : Bool) (i : ℕ) : ℕ :=
  if onPrime then modulusDensityWord a i else primeDensityWord i

private theorem tail_d6 (onPrime : Bool) {n A i H : ℕ} (theta : Theta4) (wide : 160 ≤ a.cutoff) (hn : 1999 ≤ n)
    (hA : A=n^2 ∨ A=n*(n+1)) (height : a.height ≤ H)
    (score : (2:ℕ)^(4*H) ≤ (n^2+2*n)^4) (hi : i∈a.bits)
    (live : firstBit a i ≤ lastBit j) {powers : Powers}
    (checked : ValidPowers (if onPrime then i else lastBit j) (if onPrime then lastBit j else i)
      (if onPrime then i else lastBit j) (4*a.height) powers) :
    ∑ r ∈ Icc (firstBit a i) (lastBit j), cellCost a j n A i r ≤ 4*(heightDecay (4*a.height) (4*H)*value (BrunD6Budget.word powers (axisRho a onPrime i) (axisTau a onPrime i))) := by
  let ρ := value (axisRho a onPrime i)
  let τ := value (axisTau a onPrime i)
  have rho : 0 ≤ ρ := D9TerminalFirst.nonnegative _
  have tau : 0 ≤ τ := D9TerminalFirst.nonnegative _
  have endpoint : BrunD6Budget.axisPrice onPrime i (lastBit j) (4*a.height) ρ τ ≤ value (BrunD6Budget.word powers (axisRho a onPrime i) (axisTau a onPrime i)) :=
    BrunD6Budget.price_endpoint_word checked
  apply BrunD6Budget.later_moduli_sum_height live (by omega : (4*a.height) ≤ 4*H) rho _ _ endpoint (D9TerminalFirst.nonnegative _)
  intro r hr
  have mCount := modulus_count (j:=j) (mem_Icc.mp hr).1
  have pCount := prime_count theta wide hi
  have pm := prime_box wide hi
  have um : ∀ p∈primesInBit a i, |unitWeight a i p| ≤ 1 := fun _ hp => unitWeight_abs wide hi hp
  cases onPrime
  · unfold cellCost
    rw [D9TerminalFirst.swap n A]
    exact BrunD6Budget.normalized hn hA score _ _ _ _ pm (modulus_box r) um
      (fun d _ => sieveSign_abs_le d) rho tau pCount mCount
  · exact BrunD6Budget.normalized hn hA score _ _ _ _ (modulus_box r) pm
      (fun d _ => sieveSign_abs_le d) um rho tau mCount pCount

private theorem tail_d7_ordinary {n A i H b : ℕ} (theta : Theta4) (wide : 160 ≤ a.cutoff) (hn : 1999 ≤ n)
    (hA : A=n^2 ∨ A=n*(n+1)) (height : a.height ≤ H)
    (score : (2:ℕ)^(4*H) ≤ (n^2+2*n)^4) (hi : i∈a.bits)
    (live : firstBit a i ≤ lastBit j) {powers : Powers}
    (checked : ValidPowers (lastBit j) i b (4*a.height) powers) (fits : b ≤ firstBit a i) :
    ∑ r ∈ Icc (firstBit a i) (lastBit j), cellCost a j n A i r ≤ 6*(heightDecay (4*a.height) (4*H)*value (markedRectangleWord powers ordinaryPositiveWord
        ordinaryNegativeWord (modulusDensityWord a i) (primeDensityWord i))) := by
  have endpoint := BrunLedger.price_endpoint_word false (i:=i) (r:=lastBit j)
    (ρw:=modulusDensityWord a i) (τw:=primeDensityWord i) checked ordinary_lag_words.1 ordinary_lag_words.2
  apply BrunLedger.later_moduli_sum_height (onPrime:=false) live (by omega : (4*a.height) ≤ 4*H)
    (fun _ => fits) (sqrt_nonneg _) _ _ endpoint (D9TerminalFirst.nonnegative _)
  intro r hr
  unfold cellCost
  rw [D9TerminalFirst.swap n A]
  have mCount := modulus_count (j:=j) (mem_Icc.mp hr).1
  have pCount := prime_count theta wide hi
  have bf := fits.trans (mem_Icc.mp hr).1
  have radius : 0 < (2:ℕ)^b := by positivity
  exact halfTent_D7_quarter_score (p:=r) (t:=i) (j:=b) (a:=4*H) hn hA bf score
    (primesInBit a i) (moduliInBit a j r) (unitWeight a i) sieveSign (prime_box wide hi) (modulus_box r)
    (fun _ hp => unitWeight_abs wide hi hp) (fun d _ => sieveSign_abs_le d)
    (D9TerminalFirst.nonnegative _) (D9TerminalFirst.nonnegative _) (by norm_num : (0:ℝ) ≤ 4/15) (by norm_num : (0:ℝ) ≤ 4/3) pCount mCount
    (fun _ _ => (ordinary_lag_budgets radius).1) (fun _ _ => (ordinary_lag_budgets radius).2)

private theorem tail_d7_prime {n A i H b lag : ℕ} (theta : Theta4) (wide : 160 ≤ a.cutoff) (hn : 1999 ≤ n)
    (hA : A=n^2 ∨ A=n*(n+1)) (height : a.height ≤ H)
    (score : (2:ℕ)^(4*H) ≤ (n^2+2*n)^4) (hi : i∈a.bits)
    (live : firstBit a i ≤ lastBit j) {powers : Powers}
    (checked : ValidPowers i (lastBit j) b (4*a.height) powers) (positive : 1 ≤ b) (fits : b ≤ i) (limit : b ≤ 4096)
    (extra : PowerWord (-(b:ℤ)) 8 lag) :
    ∑ r ∈ Icc (firstBit a i) (lastBit j), cellCost a j n A i r ≤ 4*(heightDecay (4*a.height) (4*H)*value (markedRectangleWord powers (primePositiveWord b)
        (primeNegativeWord b lag) (primeDensityWord i) (modulusDensityWord a i))) := by
  let α : ℝ := (originalPositive b:ℝ)
  let β : ℝ := min (4/3) ((2:ℝ)^(-(b:ℝ)/8)+1600/(207*(b:ℝ)))
  have an : 0 ≤ α := by
    unfold α originalPositive
    push_cast
    exact le_min (by norm_num) (mul_nonneg (by norm_num) (le_min (by norm_num) (by positivity)))
  have bn : 0 ≤ β := le_min (by norm_num) (by positivity)
  have endpoint := BrunLedger.price_endpoint_word true (i:=i) (r:=lastBit j)
    (ρw:=primeDensityWord i) (τw:=modulusDensityWord a i) checked
    (primePositiveWord_sound positive) (primeNegativeWord_sound positive extra)
  apply BrunLedger.later_moduli_sum_height (onPrime:=true) live (by omega : (4*a.height) ≤ 4*H)
    (by simp) (sqrt_nonneg _) _ _ endpoint (D9TerminalFirst.nonnegative _)
  intro r hr
  have mCount := modulus_count (j:=j) (mem_Icc.mp hr).1
  have pCount := prime_count theta wide hi
  have pm := prime_box wide hi
  have lower : a.cutoff/4 ≤ i := (mem_Ico.mp hi).1
  have ip : 2 ≤ i := by omega
  have pr : ∀ p∈primesInBit a i, p.Prime := fun p hp => (prime_mem wide hi hp).1
  exact halfTent_D7_quarter_score (p:=i) (t:=r) (j:=b) (a:=4*H) hn hA fits score
    (moduliInBit a j r) (primesInBit a i) sieveSign (unitWeight a i) (modulus_box r) pm
    (fun d _ => sieveSign_abs_le d) (fun _ hp => unitWeight_abs wide hi hp)
    (D9TerminalFirst.nonnegative _) (D9TerminalFirst.nonnegative _) an bn mCount pCount
    (fun _ hu => (prime_lag_budgets ip positive fits limit pm pr hu).1)
    (fun _ hu => (prime_lag_budgets ip positive fits limit pm pr hu).2)

private theorem tail_sound {n A i H : ℕ} (theta : Theta4) (wide : 160 ≤ a.cutoff) (hn : 1999 ≤ n)
    (hA : A=n^2 ∨ A=n*(n+1)) (height : a.height ≤ H)
    (score : (2:ℕ)^(4*H) ≤ (n^2+2*n)^4) (hi : i∈a.bits)
    {c : RectangleChoice} (hc : valid a c i j) :
    ∑ r ∈ Icc (firstBit a i) (lastBit j), cellCost a j n A i r ≤ (c.factor:ℝ)*(heightDecay (4*a.height) (4*H)*value (boxPriceWord a c i)) := by
  obtain ⟨_,live,checked⟩ := hc
  rcases c with ⟨onPrime,differenced,shift,powers,lagWord⟩
  cases differenced
  · simpa [RectangleChoice.factor,boxPriceWord,axisRho,axisTau] using
      tail_d6 onPrime theta wide hn hA height score hi live checked
  · obtain ⟨powers_ok,pos,fits,cap,extra⟩ := checked
    cases onPrime
    · simpa [RectangleChoice.factor,boxPriceWord] using
        tail_d7_ordinary theta wide hn hA height score hi live powers_ok extra
    · simpa [RectangleChoice.factor,boxPriceWord] using
        tail_d7_prime theta wide hn hA height score hi live powers_ok pos fits cap extra

private theorem normalized {n A i H : ℕ} (theta : Theta4) (wide : 160 ≤ a.cutoff) (hn : 1999 ≤ n)
    (hA : A=n^2 ∨ A=n*(n+1)) (height : a.height ≤ H)
    (score : (2:ℕ)^(4*H) ≤ (n^2+2*n)^4) (hi : i∈a.bits)
    {c : RectangleChoice} (hc : valid a c i j) :
    |halfTentRectangle n A (upperModuli a.cutoff j) (primesInBit a i) sieveSign (unitWeight a i)| /
        sqrt ((n:ℝ)^2+2*n) ≤ heightDecay (4*a.height) (4*H)*
      ((firstBit a i:ℝ)*value (earlyWord a)+(c.factor:ℝ)*value (boxPriceWord a c i)) := by
  let g := heightDecay (4*a.height) (4*H)
  let S := sqrt ((n:ℝ)^2+2*n)
  have live : firstBit a i ≤ lastBit j := hc.2.1
  have part := BrunLedger.modulus_partition n A (upperModuli a.cutoff j) (primesInBit a i)
    (Icc 0 (lastBit j)) sieveSign (unitWeight a i) (fun d hd => covers hc.1 hd)
  change (∑ r ∈ Icc 0 (lastBit j), halfTentRectangle n A (moduliInBit a j r) (primesInBit a i) sieveSign (unitWeight a i)) = _ at part
  have pref : ∑ r ∈ Ico 0 (firstBit a i), cellCost a j n A i r ≤ (firstBit a i:ℝ)*(g*value (earlyWord a)) := by
    calc
      _ ≤ ∑ _r ∈ Ico 0 (firstBit a i), g*value (earlyWord a) := by
        apply sum_le_sum
        intro r hr
        exact early_cell hn height (mem_Ico.mp hr).2 score _ _ _ _
          (modulus_box r) (prime_box wide hi) (fun d _ => sieveSign_abs_le d)
          (fun _ hp => unitWeight_abs wide hi hp)
      _ = _ := by simp
  have tail := tail_sound theta wide hn hA height score hi hc
  have all : Icc 0 (lastBit j) = Ico 0 (lastBit j+1) := by
    ext r
    simp only [mem_Icc,mem_Ico]
    omega
  have tailRange : Icc (firstBit a i) (lastBit j) = Ico (firstBit a i) (lastBit j+1) := by
    ext r
    simp only [mem_Icc,mem_Ico]
    omega
  rw [←part]
  calc
    _ ≤ (∑ r ∈ Icc 0 (lastBit j),
        |halfTentRectangle n A (moduliInBit a j r) (primesInBit a i) sieveSign (unitWeight a i)|)/S :=
      div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (sqrt_nonneg _)
    _ = ∑ r ∈ Icc 0 (lastBit j), cellCost a j n A i r := by rw [Finset.sum_div]; rfl
    _ = (∑ r ∈ Ico 0 (firstBit a i), cellCost a j n A i r) +
        ∑ r ∈ Icc (firstBit a i) (lastBit j), cellCost a j n A i r := by
      rw [all,tailRange]
      exact (Finset.sum_Ico_consecutive _ (Nat.zero_le _) (by omega)).symm
    _ ≤ _ := (add_le_add pref tail).trans_eq (by dsimp only [g]; ring)

theorem volume_nonneg (a : Anchor) (n : ℕ) : 0 ≤ halfTableVolume n a.cutoff := by
  unfold halfTableVolume
  exact mul_nonneg (Nat.cast_nonneg _) (LegendreP2.BlockSieve.V_pos
    (fun _ h => (HalfTable.mem_quarterPrefix.mp h).1)).le

private theorem normalization (theta : Theta4) (wide : 160 ≤ a.cutoff) {n : ℕ} (hn : 1999 ≤ n) :
    sqrt ((n:ℝ)^2+2*n) ≤ ((31:ℝ)/50)*a.cutoff*halfTableVolume n a.cutoff := by
  have same : Volume.sievePrimes (boundary a.cutoff) = quarterPrefix a.cutoff := by
    ext p
    exact Volume.mem_sievePrimes.trans HalfTable.mem_quarterPrefix.symm
  have raw := ExplicitPrimeEstimates.half_normalization theta hn (by omega : 88 ≤ a.cutoff)
  change sqrt ((n^2+2*n:ℕ):ℝ) ≤ (31:ℝ)/50*a.cutoff*((halfRadius n:ℝ)*
    LegendreP2.BlockSieve.V (Volume.sievePrimes (boundary a.cutoff))) at raw
  rw [same] at raw
  push_cast at raw
  exact raw

private theorem normalized_word (a : Anchor) (c : RectangleChoice) (i : ℕ) :
    value (markWord a i)*((31:ℝ)/50*a.cutoff)*
        ((firstBit a i:ℝ)*value (earlyWord a)+(c.factor:ℝ)*value (boxPriceWord a c i)) ≤ value (spatialWord a c i) := by
  let N := ((31:ℝ)/50)*a.cutoff
  let U := normalizationWord a
  let lo := earlyWord a
  let hi := boxPriceWord a c i
  let total := firstBit a i*productWord U lo + c.factor*productWord U hi
  have bound : N ≤ value U := by
    have k := fractionWord_sound (248*a.cutoff) 400 (by decide)
    push_cast at k
    unfold N U normalizationWord
    convert k using 1
    ring
  have charge (k : ℕ) : N*value k ≤ value (productWord U k) :=
    (mul_le_mul_of_nonneg_right bound (D9TerminalFirst.nonnegative k)).trans (productWord_sound U k)
  have step : N*((firstBit a i:ℝ)*value lo+(c.factor:ℝ)*value hi) ≤ value total := calc
    _ = (firstBit a i:ℝ)*(N*value lo)+(c.factor:ℝ)*(N*value hi) := by ring
    _ ≤ (firstBit a i:ℝ)*value (productWord U lo)+(c.factor:ℝ)*value (productWord U hi) :=
      add_le_add (mul_le_mul_of_nonneg_left (charge lo) (Nat.cast_nonneg _))
        (mul_le_mul_of_nonneg_left (charge hi) (Nat.cast_nonneg _))
    _ = _ := by unfold value total; push_cast; ring
  calc
    _ = value (markWord a i)*(N*((firstBit a i:ℝ)*value lo+(c.factor:ℝ)*value hi)) := by ring
    _ ≤ value (markWord a i)*value total :=
      mul_le_mul_of_nonneg_left step (D9TerminalFirst.nonnegative _)
    _ ≤ _ := productWord_sound _ _

theorem rectangle_sound {n A i H : ℕ} (theta : Theta4) (wide : 160 ≤ a.cutoff) (hn : 1999 ≤ n)
    (hA : A=n^2 ∨ A=n*(n+1)) (height : a.height ≤ H)
    (score : (2:ℕ)^(4*H) ≤ (n^2+2*n)^4) (hi : i∈a.bits)
    {c : RectangleChoice} (hc : valid a c i j) :
    |halfTentRectangle n A (upperModuli a.cutoff j) (primesInBit a i) sieveSign (weight a.mark)| ≤ heightDecay (4*a.height) (4*H)*value (spatialWord a c i)*halfTableVolume n a.cutoff := by
  let g := heightDecay (4*a.height) (4*H)
  let W := value (markWord a i)
  let S := sqrt ((n:ℝ)^2+2*n)
  let V := halfTableVolume n a.cutoff
  let term := (firstBit a i:ℝ)*value (earlyWord a)+(c.factor:ℝ)*value (boxPriceWord a c i)
  have gp : 0 ≤ g := (heightDecay_pos _ _).le
  have wp : 0<W := mark_word_pos hi
  have vp : 0 ≤ V := volume_nonneg a n
  have sp : 0<S := by
    have npos : (0:ℝ)<n := Nat.cast_pos.mpr (by omega)
    dsimp [S]
    positivity
  have term_nonneg : 0 ≤ term := add_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (D9TerminalFirst.nonnegative _)) (mul_nonneg (Nat.cast_nonneg _) (D9TerminalFirst.nonnegative _))
  have scaled :
      |halfTentRectangle n A (upperModuli a.cutoff j) (primesInBit a i) sieveSign (weight a.mark)| =
      W*|halfTentRectangle n A (upperModuli a.cutoff j) (primesInBit a i) sieveSign (unitWeight a i)| := by
    have eq := BrunMarkedAdapter.rescale_prime_axis n A (upperModuli a.cutoff j)
      (primesInBit a i) sieveSign (weight a.mark) W wp.ne'
    have shape : (fun p => weight a.mark p / W) = unitWeight a i := by
      funext p
      rfl
    rw [eq,abs_mul,abs_of_nonneg wp.le,shape]
  calc
    _ = _ := scaled
    _ ≤ W*((g*term)*S) := mul_le_mul_of_nonneg_left
      ((div_le_iff₀ sp).mp (normalized theta wide hn hA height score hi hc)) wp.le
    _ ≤ W*((g*term)*((31:ℝ)/50*a.cutoff*V)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (normalization theta wide hn) (mul_nonneg gp term_nonneg)) wp.le
    _ = g*(W*((31:ℝ)/50*a.cutoff)*term)*V := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (normalized_word a c i) gp) vp

/-- Convert a complete finite selection of checked rectangles into one spatial budget. -/
theorem rectangles_sound {n A H E : ℕ} (theta : Theta4) (wide : 160 ≤ a.cutoff) (hn : 1999 ≤ n)
    (hA : A=n^2 ∨ A=n*(n+1)) (height : a.height ≤ H)
    (score : (2:ℕ)^(4*H) ≤ (n^2+2*n)^4)
    (levels : ℕ → ℕ) (rows : ℕ → RectangleChoice) (checked : ∀ i∈a.bits, valid a (rows i) i (levels i))
    (budget : (∑ i∈a.bits, spatialWord a (rows i) i) ≤ E) :
    (∑ i∈a.bits,
      |halfTentRectangle n A (upperModuli a.cutoff (levels i)) (primesInBit a i) sieveSign (weight a.mark)|) ≤ heightDecay (4*a.height) (4*H)*value E*halfTableVolume n a.cutoff := by
  let g := heightDecay (4*a.height) (4*H)
  let V := halfTableVolume n a.cutoff
  have values : ∑ i∈a.bits, value (spatialWord a (rows i) i) ≤ value E := by
    unfold value
    rw [← Finset.sum_div,← Nat.cast_sum]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr budget) (by positivity)
  calc
    _ ≤ ∑ i∈a.bits, g*value (spatialWord a (rows i) i)*V :=
      sum_le_sum (fun i hi => rectangle_sound theta wide hn hA height score hi (checked i hi))
    _ = g*(∑ i∈a.bits, value (spatialWord a (rows i) i))*V := by rw [mul_sum,sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left values (heightDecay_pos _ _).le) (volume_nonneg a n)

#print axioms early_cell
#print axioms rectangle_sound
#print axioms rectangles_sound

end
end OppermannP2.D9Terminal
