import OppermannP2.Analytic.HighMarkedRosser
import OppermannP2.Analytic.BrunHeightDecay

/-! Spatial rectangles for the 701 marked-prime bits in the first terminal band. -/

namespace OppermannP2.D9TerminalFirst

open Finset Real BrunBudget FineD9 HighMarkedRosser
open SievePointwise (score)
open LegendreP2.DyadicPrimeMass (Theta4 boundary)
open HalfTable (halfTableVolume quarterPrefix)
open BrunMarkedAdapter (sieveSign sieveSign_abs_le)
open BrunRectangle (ordinary_lag_budgets prime_lag_budgets)
open BrunLag (originalPositive)
open private BrunMarkedAdapter.rescale_prime_axis from OppermannP2.Analytic.BrunMarkedAdapter

noncomputable section

set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 1500000

open Lean Elab Term in
elab "terminal1837SpatialLevels%" : term => do
  let bytes ← IO.FS.readBinFile "data/terminal-1837.levels"
  unless bytes.size = 1402 do throwError "expected 701 marked levels for the first terminal band"
  return toExpr (Array.ofFn fun i : Fin 701 => bytes[2*i.val]!.toNat + 256*bytes[2*i.val+1]!.toNat)

private def spatialLevels : Array ℕ := terminal1837SpatialLevels%

def spatialLevel (i : ℕ) : ℕ := spatialLevels[i-185]?.getD 0

attribute [local irreducible] spatialLevel upperModuli

private theorem swap (n A : ℕ) (M B : Finset ℕ) (w c : ℕ → ℝ) :
    halfTentRectangle n A M B w c = halfTentRectangle n A B M c w := by
  unfold halfTentRectangle
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro m _
  rw [mul_comm m b,mul_comm (w m) (c b)]

def firstBit (i : ℕ) : ℕ := BrunLedger.firstModulusBit 1837 i
def lastBit (i : ℕ) : ℕ := (spatialLevel i+3)/4-3

def primesInBit (i : ℕ) : Finset ℕ :=
  FinePrimeMass.block (markedBitLo 742 i) (markedBitHi 3626 i)

def moduliInBit (i r : ℕ) : Finset ℕ :=
  (upperModuli 742 (spatialLevel i)).filter (fun d => d.log2 = r)

def primeDensityWord (i : ℕ) : ℕ := fractionWord 1001 (690*i)
def modulusDensityWord (i : ℕ) : ℕ := if 15 ≤ firstBit i then fractionWord 623 1000 else unit
def markWord (i : ℕ) : ℕ := fractionWord (3626-max 742 (4*i)) 3626
abbrev normalizationWord : ℕ := fractionWord (248*742) 400

structure RectangleChoice where
  onPrime : Bool
  differenced : Bool
  shift : ℕ
  powers : Powers
  lagWord : ℕ

def RectangleChoice.boxPriceWord (c : RectangleChoice) (i : ℕ) : ℕ :=
  let ρ := if c.onPrime then primeDensityWord i else modulusDensityWord i
  let τ := if c.onPrime then modulusDensityWord i else primeDensityWord i
  if c.differenced then
    markedRectangleWord c.powers
      (if c.onPrime then primePositiveWord c.shift else ordinaryPositiveWord)
      (if c.onPrime then primeNegativeWord c.shift c.lagWord else ordinaryNegativeWord) ρ τ
  else BrunD6Budget.word c.powers ρ τ

def RectangleChoice.factor (c : RectangleChoice) : ℕ :=
  if c.differenced && !c.onPrime then 6 else 4

def RectangleChoice.spatialWord (c : RectangleChoice) (i : ℕ) : ℕ :=
  productWord (markWord i)
    (firstBit i*productWord normalizationWord 1 + c.factor*productWord normalizationWord (c.boxPriceWord i))

def RectangleChoice.Valid (c : RectangleChoice) (i : ℕ) : Prop :=
  let p := if c.onPrime then i else lastBit i
  let t := if c.onPrime then lastBit i else i
  9 ≤ spatialLevel i ∧ firstBit i ≤ lastBit i ∧
    if c.differenced then
      ValidPowers p t c.shift 7348 c.powers ∧ 1 ≤ c.shift ∧ c.shift ≤ p ∧ c.shift ≤ 4096 ∧
        (if c.onPrime then PowerWord (-(c.shift:ℤ)) 8 c.lagWord else c.shift ≤ firstBit i)
    else ValidPowers p t p 7348 c.powers

instance (c : RectangleChoice) (i : ℕ) : Decidable (c.Valid i) := by
  unfold RectangleChoice.Valid
  infer_instance

private theorem nonnegative (w : ℕ) : 0 ≤ value w := by unfold value; positivity

private theorem prime_mem {i p : ℕ} (hi : i∈Ico 185 886) (hp : p∈primesInBit i) :
    p.Prime ∧ FinePrimeMass.boundary (markedBitLo 742 i) ≤ p ∧
      (p:ℝ) < FinePrimeMass.boundary (markedBitHi 3626 i) := by
  have lift := mem_Ico.mp hi
  exact (FinePrimeMass.mem_block (by unfold markedBitLo; omega)
    (by unfold markedBitLo markedBitHi; omega)).mp hp

private theorem prime_box {i : ℕ} (hi : i∈Ico 185 886) : primesInBit i ⊆ Ico (2^i) (2*2^i) := by
  intro p hp
  obtain ⟨_,lo,up⟩ := prime_mem hi hp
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

private theorem modulus_box (i r : ℕ) : moduliInBit i r ⊆ Ico (2^r) (2*2^r) := by
  intro d hd
  obtain ⟨support,hr⟩ := mem_filter.mp hd
  have pos := (HighMarkedRosser.squarefree support).ne_zero
  rw [← hr]
  exact mem_Ico.mpr ⟨Nat.log2_self_le pos, by simpa [pow_succ,mul_comm] using (@Nat.lt_log2_self d)⟩

private theorem covers {i d : ℕ} (valid : 9 ≤ spatialLevel i) (hd : d ∈ upperModuli 742 (spatialLevel i)) :
    d.log2 ∈ Icc 0 (lastBit i) := by
  have cap : d < 2^(lastBit i+1) := HighMarkedRosser.modulus_limit valid hd
  have low := Nat.log2_self_le (HighMarkedRosser.squarefree hd).ne_zero
  have hlog := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp (low.trans_lt cap)
  exact mem_Icc.mpr ⟨Nat.zero_le _,by omega⟩

private theorem prime_count (theta : Theta4) {i : ℕ} (hi : i∈Ico 185 886) :
    ((primesInBit i).card:ℝ) ≤ value (primeDensityWord i)*((2^i:ℕ):ℝ) := by
  have incl : primesInBit i ⊆ ((Ico (2^i) (2*2^i)).filter Nat.Prime) :=
    fun p hp => mem_filter.mpr ⟨prime_box hi hp,(prime_mem hi hp).1⟩
  have ib := (mem_Ico.mp hi).1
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

private theorem modulus_count {i r : ℕ} (hr : firstBit i ≤ r) :
    ((moduliInBit i r).card:ℝ) ≤ value (modulusDensityWord i)*((2^r:ℕ):ℝ) := by
  unfold modulusDensityWord
  split
  next h =>
    have incl : moduliInBit i r ⊆ ((Ico (2^r) (2*2^r)).filter Squarefree) :=
      fun d hd => mem_filter.mpr
        ⟨modulus_box i r hd,HighMarkedRosser.squarefree (mem_filter.mp hd).1⟩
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
    exact_mod_cast (card_le_card (modulus_box i r)).trans (by simp [two_mul])

private theorem mark_sub_pos {i : ℕ} (hi : i∈Ico 185 886) : max 742 (4*i) < 3626 := by
  have h := (mem_Ico.mp hi).2
  omega

private theorem mark_word_pos {i : ℕ} (hi : i∈Ico 185 886) : 0 < value (markWord i) := by
  have h : 0 < 3626-max 742 (4*i) := Nat.sub_pos_of_lt (mark_sub_pos hi)
  exact (div_pos (Nat.cast_pos.mpr h) (by norm_num)).trans_le
    (fractionWord_sound _ _ (by decide))

private theorem weight_le {i p : ℕ} (hi : i∈Ico 185 886) (hp : p∈primesInBit i) :
    0 ≤ weight 3626 p ∧ weight 3626 p ≤ value (markWord i) := by
  have h := (prime_mem hi hp).2.1
  have lb : (0:ℝ) < log 2 := log_pos (by norm_num)
  have hlog := Real.log_le_log (by unfold FinePrimeMass.boundary; positivity) h
  rw [FinePrimeMass.boundary_log] at hlog
  have m : ((max 742 (4*i):ℕ):ℝ) ≤ score p := by
    have cast : ((markedBitLo 742 i:ℕ):ℝ) = 4*(max 742 (4*i):ℕ) := by
      have ids : markedBitLo 742 i = 4*max 742 (4*i) := by unfold markedBitLo; omega
      exact_mod_cast ids
    rw [cast] at hlog
    have q := (le_div_iff₀ lb).mpr hlog
    unfold score Real.logb
    linarith
  have top := mark_sub_pos hi
  have slope : ((max 742 (4*i):ℕ):ℝ) ≤ 3626 := by exact_mod_cast top.le
  refine ⟨by unfold weight; positivity,?_⟩
  unfold weight markWord
  have bound := fractionWord_sound (3626-max 742 (4*i)) 3626 (by decide)
  rw [Nat.cast_sub top.le] at bound
  exact (div_le_div_of_nonneg_right (max_le (sub_nonneg.mpr slope) (sub_le_sub_left m _)) (by norm_num)).trans bound

private def unitWeight (i p : ℕ) : ℝ := weight 3626 p / value (markWord i)

private theorem unitWeight_abs {i p : ℕ} (hi : i∈Ico 185 886) (hp : p∈primesInBit i) :
    |unitWeight i p| ≤ 1 := by
  have w := weight_le hi hp
  have v := mark_word_pos hi
  unfold unitWeight
  rw [abs_of_nonneg (div_nonneg w.1 v.le),div_le_one v]
  exact w.2

private def cellCost (n A i r : ℕ) : ℝ :=
  |halfTentRectangle n A (moduliInBit i r) (primesInBit i) sieveSign (unitWeight i)| /
    sqrt ((n:ℝ)^2+2*n)

private def axisRho (onPrime : Bool) (i : ℕ) : ℕ :=
  if onPrime then primeDensityWord i else modulusDensityWord i

private def axisTau (onPrime : Bool) (i : ℕ) : ℕ :=
  if onPrime then modulusDensityWord i else primeDensityWord i

private theorem tail_d6 (onPrime : Bool) {n A i H : ℕ} (theta : Theta4) (hn : 1999 ≤ n)
    (hA : A=n^2 ∨ A=n*(n+1)) (height : 1837 ≤ H)
    (score : (2:ℕ)^(4*H) ≤ (n^2+2*n)^4) (hi : i∈Ico 185 886)
    (live : firstBit i ≤ lastBit i) {powers : Powers}
    (checked : ValidPowers (if onPrime then i else lastBit i) (if onPrime then lastBit i else i)
      (if onPrime then i else lastBit i) 7348 powers) :
    ∑ r ∈ Icc (firstBit i) (lastBit i), cellCost n A i r ≤ 4*(heightDecay 7348 (4*H)*value (BrunD6Budget.word powers (axisRho onPrime i) (axisTau onPrime i))) := by
  let ρ := value (axisRho onPrime i)
  let τ := value (axisTau onPrime i)
  have rho : 0 ≤ ρ := nonnegative _
  have tau : 0 ≤ τ := nonnegative _
  have endpoint : BrunD6Budget.axisPrice onPrime i (lastBit i) 7348 ρ τ ≤ value (BrunD6Budget.word powers (axisRho onPrime i) (axisTau onPrime i)) :=
    BrunD6Budget.price_endpoint_word checked
  apply BrunD6Budget.later_moduli_sum_height live (by omega : 7348 ≤ 4*H) rho _ _ endpoint (nonnegative _)
  intro r hr
  have mCount := modulus_count (mem_Icc.mp hr).1
  have pCount := prime_count theta hi
  have pm := prime_box hi
  have um : ∀ p∈primesInBit i, |unitWeight i p| ≤ 1 := fun _ hp => unitWeight_abs hi hp
  cases onPrime
  · unfold cellCost
    rw [swap n A]
    exact BrunD6Budget.normalized hn hA score _ _ _ _ pm (modulus_box i r) um
      (fun d _ => sieveSign_abs_le d) rho tau pCount mCount
  · exact BrunD6Budget.normalized hn hA score _ _ _ _ (modulus_box i r) pm
      (fun d _ => sieveSign_abs_le d) um rho tau mCount pCount

private theorem tail_d7_ordinary {n A i H b : ℕ} (theta : Theta4) (hn : 1999 ≤ n)
    (hA : A=n^2 ∨ A=n*(n+1)) (height : 1837 ≤ H)
    (score : (2:ℕ)^(4*H) ≤ (n^2+2*n)^4) (hi : i∈Ico 185 886)
    (live : firstBit i ≤ lastBit i) {powers : Powers}
    (checked : ValidPowers (lastBit i) i b 7348 powers) (fits : b ≤ firstBit i) :
    ∑ r ∈ Icc (firstBit i) (lastBit i), cellCost n A i r ≤ 6*(heightDecay 7348 (4*H)*value (markedRectangleWord powers ordinaryPositiveWord
        ordinaryNegativeWord (modulusDensityWord i) (primeDensityWord i))) := by
  have endpoint := BrunLedger.price_endpoint_word false (i:=i) (r:=lastBit i)
    (ρw:=modulusDensityWord i) (τw:=primeDensityWord i) checked ordinary_lag_words.1 ordinary_lag_words.2
  apply BrunLedger.later_moduli_sum_height (onPrime:=false) live (by omega : 7348 ≤ 4*H)
    (fun _ => fits) (sqrt_nonneg _) _ _ endpoint (nonnegative _)
  intro r hr
  unfold cellCost
  rw [swap n A]
  have mCount := modulus_count (mem_Icc.mp hr).1
  have pCount := prime_count theta hi
  have bf := fits.trans (mem_Icc.mp hr).1
  have radius : 0 < (2:ℕ)^b := by positivity
  exact halfTent_D7_quarter_score (p:=r) (t:=i) (j:=b) (a:=4*H) hn hA bf score
    (primesInBit i) (moduliInBit i r) (unitWeight i) sieveSign (prime_box hi) (modulus_box i r)
    (fun _ hp => unitWeight_abs hi hp) (fun d _ => sieveSign_abs_le d)
    (nonnegative _) (nonnegative _) (by norm_num : (0:ℝ) ≤ 4/15) (by norm_num : (0:ℝ) ≤ 4/3) pCount mCount
    (fun _ _ => (ordinary_lag_budgets radius).1) (fun _ _ => (ordinary_lag_budgets radius).2)

private theorem tail_d7_prime {n A i H b lag : ℕ} (theta : Theta4) (hn : 1999 ≤ n)
    (hA : A=n^2 ∨ A=n*(n+1)) (height : 1837 ≤ H)
    (score : (2:ℕ)^(4*H) ≤ (n^2+2*n)^4) (hi : i∈Ico 185 886)
    (live : firstBit i ≤ lastBit i) {powers : Powers}
    (checked : ValidPowers i (lastBit i) b 7348 powers) (positive : 1 ≤ b) (fits : b ≤ i) (limit : b ≤ 4096)
    (extra : PowerWord (-(b:ℤ)) 8 lag) :
    ∑ r ∈ Icc (firstBit i) (lastBit i), cellCost n A i r ≤ 4*(heightDecay 7348 (4*H)*value (markedRectangleWord powers (primePositiveWord b)
        (primeNegativeWord b lag) (primeDensityWord i) (modulusDensityWord i))) := by
  let α : ℝ := (originalPositive b:ℝ)
  let β : ℝ := min (4/3) ((2:ℝ)^(-(b:ℝ)/8)+1600/(207*(b:ℝ)))
  have an : 0 ≤ α := by
    unfold α originalPositive
    push_cast
    exact le_min (by norm_num) (mul_nonneg (by norm_num) (le_min (by norm_num) (by positivity)))
  have bn : 0 ≤ β := le_min (by norm_num) (by positivity)
  have endpoint := BrunLedger.price_endpoint_word true (i:=i) (r:=lastBit i)
    (ρw:=primeDensityWord i) (τw:=modulusDensityWord i) checked
    (primePositiveWord_sound positive) (primeNegativeWord_sound positive extra)
  apply BrunLedger.later_moduli_sum_height (onPrime:=true) live (by omega : 7348 ≤ 4*H)
    (by simp) (sqrt_nonneg _) _ _ endpoint (nonnegative _)
  intro r hr
  have mCount := modulus_count (mem_Icc.mp hr).1
  have pCount := prime_count theta hi
  have pm := prime_box hi
  have ip : 2 ≤ i := (by decide : 2 ≤ 185).trans (mem_Ico.mp hi).1
  have pr : ∀ p∈primesInBit i, p.Prime := fun p hp => (prime_mem hi hp).1
  exact halfTent_D7_quarter_score (p:=i) (t:=r) (j:=b) (a:=4*H) hn hA fits score
    (moduliInBit i r) (primesInBit i) sieveSign (unitWeight i) (modulus_box i r) pm
    (fun d _ => sieveSign_abs_le d) (fun _ hp => unitWeight_abs hi hp)
    (nonnegative _) (nonnegative _) an bn mCount pCount
    (fun _ hu => (prime_lag_budgets ip positive fits limit pm pr hu).1)
    (fun _ hu => (prime_lag_budgets ip positive fits limit pm pr hu).2)

private theorem tail_sound {n A i H : ℕ} (theta : Theta4) (hn : 1999 ≤ n)
    (hA : A=n^2 ∨ A=n*(n+1)) (height : 1837 ≤ H)
    (score : (2:ℕ)^(4*H) ≤ (n^2+2*n)^4) (hi : i∈Ico 185 886)
    {c : RectangleChoice} (hc : c.Valid i) :
    ∑ r ∈ Icc (firstBit i) (lastBit i), cellCost n A i r ≤ (c.factor:ℝ)*(heightDecay 7348 (4*H)*value (c.boxPriceWord i)) := by
  obtain ⟨_,live,checked⟩ := hc
  rcases c with ⟨onPrime,differenced,shift,powers,lagWord⟩
  cases differenced
  · simpa [RectangleChoice.factor,RectangleChoice.boxPriceWord,axisRho,axisTau] using
      tail_d6 onPrime theta hn hA height score hi live checked
  · obtain ⟨powers_ok,pos,fits,cap,extra⟩ := checked
    cases onPrime
    · simpa [RectangleChoice.factor,RectangleChoice.boxPriceWord] using
        tail_d7_ordinary theta hn hA height score hi live powers_ok extra
    · simpa [RectangleChoice.factor,RectangleChoice.boxPriceWord] using
        tail_d7_prime theta hn hA height score hi live powers_ok pos fits cap extra

private theorem normalized {n A i H : ℕ} (theta : Theta4) (hn : 1999 ≤ n)
    (hA : A=n^2 ∨ A=n*(n+1)) (height : 1837 ≤ H)
    (score : (2:ℕ)^(4*H) ≤ (n^2+2*n)^4) (hi : i∈Ico 185 886)
    {c : RectangleChoice} (hc : c.Valid i) :
    |halfTentRectangle n A (upperModuli 742 (spatialLevel i)) (primesInBit i) sieveSign (unitWeight i)| /
        sqrt ((n:ℝ)^2+2*n) ≤ heightDecay 7348 (4*H)*
      ((firstBit i:ℝ)*value 1+(c.factor:ℝ)*value (c.boxPriceWord i)) := by
  let g := heightDecay 7348 (4*H)
  let S := sqrt ((n:ℝ)^2+2*n)
  have live : firstBit i ≤ lastBit i := hc.2.1
  have part := BrunLedger.modulus_partition n A (upperModuli 742 (spatialLevel i)) (primesInBit i)
    (Icc 0 (lastBit i)) sieveSign (unitWeight i) (fun d hd => covers hc.1 hd)
  change (∑ r ∈ Icc 0 (lastBit i), halfTentRectangle n A (moduliInBit i r) (primesInBit i) sieveSign (unitWeight i)) = _ at part
  have pref : ∑ r ∈ Ico 0 (firstBit i), cellCost n A i r ≤ (firstBit i:ℝ)*(g*value 1) := by
    calc
      _ ≤ ∑ _r ∈ Ico 0 (firstBit i), g*value 1 := by
        apply sum_le_sum
        intro r hr
        have hr' := (mem_Ico.mp hr).2
        have exp : 43+2*(r+i)+2 ≤ 1837 := by
          unfold firstBit BrunLedger.firstModulusBit at hr'
          omega
        exact BrunLedger.early_modulus_cell_height hn height exp score _ _ _ _
          (modulus_box i r) (prime_box hi) (fun d _ => sieveSign_abs_le d)
          (fun _ hp => unitWeight_abs hi hp)
      _ = _ := by simp
  have tail := tail_sound theta hn hA height score hi hc
  have all : Icc 0 (lastBit i) = Ico 0 (lastBit i+1) := by
    ext r
    simp only [mem_Icc,mem_Ico]
    omega
  have tailRange : Icc (firstBit i) (lastBit i) = Ico (firstBit i) (lastBit i+1) := by
    ext r
    simp only [mem_Icc,mem_Ico]
    omega
  rw [←part]
  calc
    _ ≤ (∑ r ∈ Icc 0 (lastBit i),
        |halfTentRectangle n A (moduliInBit i r) (primesInBit i) sieveSign (unitWeight i)|)/S :=
      div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (sqrt_nonneg _)
    _ = ∑ r ∈ Icc 0 (lastBit i), cellCost n A i r := by rw [Finset.sum_div]; rfl
    _ = (∑ r ∈ Ico 0 (firstBit i), cellCost n A i r) +
        ∑ r ∈ Icc (firstBit i) (lastBit i), cellCost n A i r := by
      rw [all,tailRange]
      exact (Finset.sum_Ico_consecutive _ (Nat.zero_le _) (by omega)).symm
    _ ≤ _ := (add_le_add pref tail).trans_eq (by dsimp only [g]; ring)

private theorem volume_nonneg (n : ℕ) : 0 ≤ halfTableVolume n 742 := by
  unfold halfTableVolume
  exact mul_nonneg (Nat.cast_nonneg _) (LegendreP2.BlockSieve.V_pos
    (fun _ h => (HalfTable.mem_quarterPrefix.mp h).1)).le

private theorem normalization (theta : Theta4) {n : ℕ} (hn : 1999 ≤ n) :
    sqrt ((n:ℝ)^2+2*n) ≤ ((31:ℝ)/50)*742*halfTableVolume n 742 := by
  have same : Volume.sievePrimes (boundary 742) = quarterPrefix 742 := by
    ext p
    exact Volume.mem_sievePrimes.trans HalfTable.mem_quarterPrefix.symm
  have raw := ExplicitPrimeEstimates.half_normalization theta hn (by decide : 88 ≤ 742)
  change sqrt ((n^2+2*n:ℕ):ℝ) ≤ (31:ℝ)/50*742*((halfRadius n:ℝ)*
    LegendreP2.BlockSieve.V (Volume.sievePrimes (boundary 742))) at raw
  rw [same] at raw
  push_cast at raw
  exact raw

private theorem normalized_word (c : RectangleChoice) (i : ℕ) :
    value (markWord i)*((31:ℝ)/50*742)*
        ((firstBit i:ℝ)*value 1+(c.factor:ℝ)*value (c.boxPriceWord i)) ≤ value (c.spatialWord i) := by
  have hn : (31:ℝ)/50*742 ≤ value normalizationWord := by
    have k := fractionWord_sound (248*742) 400 (by decide)
    norm_num only [Nat.cast_ofNat,Nat.reduceMul] at k
    convert k using 1
    norm_num
  unfold RectangleChoice.spatialWord RectangleChoice.factor
  cases h : c.differenced && !c.onPrime
  · simp only [Bool.false_eq_true,ite_false,Nat.cast_ofNat]
    exact BrunLedger.debit_word_sound (onPrime:=true) (by norm_num) (nonnegative _) hn le_rfl le_rfl le_rfl
  · simp only [ite_true,Nat.cast_ofNat]
    exact BrunLedger.debit_word_sound (onPrime:=false) (by norm_num) (nonnegative _) hn le_rfl le_rfl le_rfl

theorem rectangle_sound {n A i H : ℕ} (theta : Theta4) (hn : 1999 ≤ n)
    (hA : A=n^2 ∨ A=n*(n+1)) (height : 1837 ≤ H)
    (score : (2:ℕ)^(4*H) ≤ (n^2+2*n)^4) (hi : i∈Ico 185 886)
    {c : RectangleChoice} (hc : c.Valid i) :
    |halfTentRectangle n A (upperModuli 742 (spatialLevel i)) (primesInBit i) sieveSign (weight 3626)| ≤ heightDecay 7348 (4*H)*value (c.spatialWord i)*halfTableVolume n 742 := by
  let g := heightDecay 7348 (4*H)
  let W := value (markWord i)
  let S := sqrt ((n:ℝ)^2+2*n)
  let V := halfTableVolume n 742
  let term := (firstBit i:ℝ)*value 1+(c.factor:ℝ)*value (c.boxPriceWord i)
  have gp : 0 ≤ g := (heightDecay_pos _ _).le
  have wp : 0<W := mark_word_pos hi
  have vp : 0 ≤ V := volume_nonneg n
  have sp : 0<S := by
    have npos : (0:ℝ)<n := Nat.cast_pos.mpr (by omega)
    dsimp [S]
    positivity
  have term_nonneg : 0 ≤ term := add_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (nonnegative _)) (mul_nonneg (Nat.cast_nonneg _) (nonnegative _))
  have scaled :
      |halfTentRectangle n A (upperModuli 742 (spatialLevel i)) (primesInBit i) sieveSign (weight 3626)| =
      W*|halfTentRectangle n A (upperModuli 742 (spatialLevel i)) (primesInBit i) sieveSign (unitWeight i)| := by
    have eq := BrunMarkedAdapter.rescale_prime_axis n A (upperModuli 742 (spatialLevel i))
      (primesInBit i) sieveSign (weight 3626) W wp.ne'
    have shape : (fun p => weight 3626 p / W) = unitWeight i := by
      funext p
      rfl
    rw [eq,abs_mul,abs_of_nonneg wp.le,shape]
  calc
    _ = _ := scaled
    _ ≤ W*((g*term)*S) := mul_le_mul_of_nonneg_left
      ((div_le_iff₀ sp).mp (normalized theta hn hA height score hi hc)) wp.le
    _ ≤ W*((g*term)*((31:ℝ)/50*742*V)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (normalization theta hn) (mul_nonneg gp term_nonneg)) wp.le
    _ = g*(W*((31:ℝ)/50*742)*term)*V := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (normalized_word c i) gp) vp

/-- Convert a complete finite selection of checked rectangles into one spatial budget. -/
theorem rectangles_sound {n A H E : ℕ} (theta : Theta4) (hn : 1999 ≤ n)
    (hA : A=n^2 ∨ A=n*(n+1)) (height : 1837 ≤ H)
    (score : (2:ℕ)^(4*H) ≤ (n^2+2*n)^4)
    (rows : ℕ → RectangleChoice) (checked : ∀ i∈Ico 185 886, (rows i).Valid i)
    (budget : (∑ i∈Ico 185 886, (rows i).spatialWord i) ≤ E) :
    (∑ i∈Ico 185 886,
      |halfTentRectangle n A (upperModuli 742 (spatialLevel i)) (primesInBit i) sieveSign (weight 3626)|) ≤ heightDecay 7348 (4*H)*value E*halfTableVolume n 742 := by
  let g := heightDecay 7348 (4*H)
  let V := halfTableVolume n 742
  have values : ∑ i∈Ico 185 886, value ((rows i).spatialWord i) ≤ value E := by
    unfold value
    rw [← Finset.sum_div,← Nat.cast_sum]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr budget) (by positivity)
  calc
    _ ≤ ∑ i∈Ico 185 886, g*value ((rows i).spatialWord i)*V :=
      sum_le_sum (fun i hi => rectangle_sound theta hn hA height score hi (checked i hi))
    _ = g*(∑ i∈Ico 185 886, value ((rows i).spatialWord i))*V := by rw [mul_sum,sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left values (heightDecay_pos _ _).le) (volume_nonneg n)

#print axioms rectangles_sound

end
end OppermannP2.D9TerminalFirst
