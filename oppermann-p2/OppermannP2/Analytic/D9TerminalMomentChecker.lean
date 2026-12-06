import OppermannP2.Analytic.D9D6MomentRuns
import OppermannP2.Analytic.D9D7MomentRuns
import OppermannP2.Analytic.D9MomentProfile

/-! Quotations for terminal D6 and D7 groups sharing directed density moments. -/

namespace OppermannP2.D9TerminalMomentChecker

open Finset Real BrunBudget BrunLag BrunRectangle D9CoarseProfile

set_option Elab.async false

/-- Charge a D7 run using four precomputed density moments. The component bounds
can use any anchor score and any valid projected lag. -/
theorem d7MomentCharge_le_word {count : ℕ} (density : ℕ → ℝ)
    {rho length A B C a b c eta : ℝ}
    {rhoWord lengthWord aWord bWord cWord etaWord firstWord secondWord thirdWord normWord : ℕ}
    (lengthNonneg : 0 ≤ length) (aNonneg : 0 ≤ A) (bNonneg : 0 ≤ B) (cNonneg : 0 ≤ C)
    (rhoBound : sqrt rho ≤ value rhoWord) (lengthBound : length ≤ value lengthWord)
    (aBound : A ≤ value aWord) (bBound : B ≤ value bWord) (cBound : C ≤ value cWord)
    (etaBound : componentMoment (range count) (sqrt ∘ density) Nat.cast eta ≤ value etaWord)
    (firstBound : componentMoment (range count) (sqrt ∘ density) Nat.cast (2*a-eta) ≤ value firstWord)
    (secondBound : componentMoment (range count) (sqrt ∘ density) Nat.cast (2*b-eta) ≤ value secondWord)
    (thirdBound : componentMoment (range count) (sqrt ∘ density) Nat.cast (2*c-eta) ≤ value thirdWord)
    (normCheck : momentNormSquare aWord bWord cWord etaWord firstWord secondWord thirdWord ≤ normWord^2*unit^2) :
    d7MomentCharge count density rho length A B C a b c eta ≤
      value (productWord rhoWord (productWord lengthWord normWord)) := by
  let moment := componentMoment (range count) (sqrt ∘ density) Nat.cast
  have nonneg (s : ℝ) : 0 ≤ moment s :=
    componentMoment_nonneg _ (fun _ _ => sqrt_nonneg _) _
  let radius := sqrt (moment eta * (A^2*moment (2*a-eta) + B^2*moment (2*b-eta) + C^2*moment (2*c-eta)))
  have normBound : radius ≤ value normWord :=
    momentNorm_word_bound aNonneg bNonneg cNonneg (nonneg eta) (nonneg (2*a-eta))
      (nonneg (2*b-eta)) (nonneg (2*c-eta)) aBound bBound cBound etaBound firstBound secondBound thirdBound normCheck
  have pair : length * radius ≤ value (productWord lengthWord normWord) :=
    (mul_le_mul lengthBound normBound (sqrt_nonneg _) (by unfold value; positivity)).trans (productWord_sound _ _)
  calc
    _ = sqrt rho * (length * radius) := by unfold d7MomentCharge; dsimp only [radius,moment]; ring
    _ ≤ value rhoWord * value (productWord lengthWord normWord) :=
      mul_le_mul rhoBound pair (mul_nonneg lengthNonneg (sqrt_nonneg _)) (by unfold value; positivity)
    _ ≤ _ := productWord_sound _ _

#print axioms d7MomentCharge_le_word

end OppermannP2.D9TerminalMomentChecker

namespace OppermannP2.D9TerminalMomentChecker

open Finset Real BrunBudget BrunLag BrunRectangle D9CoarseProfile
open private upperRoot_spec from OppermannP2.Analytic.BrunBudget

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000

structure TerminalMoments where
  density : Array ℕ
  sqrtWords : Array ℕ
  linearWord : ℕ

def TerminalMoments.densityAt (m : TerminalMoments) (k : ℕ) : ℕ := m.density[k]?.getD 0

def TerminalMoments.wordAt (m : TerminalMoments) (s : ℕ) : ℕ := m.sqrtWords[s]?.getD 0

def TerminalMoments.checked (m : TerminalMoments) (count : ℕ) : Bool :=
  decide (count ≤ 13) && ((List.range 9).all fun s =>
    decide (sqrtProfileMomentWord m.densityAt count s ≤ m.wordAt s)) &&
  decide (profileMomentWord m.densityAt count 4 ≤ m.linearWord) &&
  (List.range count).all (fun k => decide (m.densityAt k ≤ unit))

theorem TerminalMoments.sqrtMoment_le {m : TerminalMoments} {count : ℕ}
    (ok : m.checked count = true) {s : ℕ} (slope : s ≤ 8) :
    componentMoment (range count) (sqrt ∘ value ∘ m.densityAt) Nat.cast ((s : ℝ)/4) ≤ value (m.wordAt s) := by
  simp only [checked,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨fits, check⟩, _⟩, _⟩ := ok
  exact (sqrtProfileMomentWord_sound m.densityAt fits slope).trans
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr
      (of_decide_eq_true (List.all_eq_true.mp check s (List.mem_range.mpr (by omega))))) (by positivity))

structure PrimeD7Receipt where
  shift : ℕ
  eta : ℕ
  diagonalPower : ℕ
  positivePower : ℕ
  negativePower : ℕ
  lagPower : ℕ
  lengthPower : ℕ
  normRoot : ℕ
  quote : ℕ

def PrimeD7Receipt.diagonalWord (r : PrimeD7Receipt) : ℕ := scaleWord r.diagonalPower 255 100

def PrimeD7Receipt.positiveWord (r : PrimeD7Receipt) : ℕ :=
  scaleWord (productWord (upperRoot (primePositiveWord r.shift * unit)) r.positivePower) 972 100

def PrimeD7Receipt.negativeWord (r : PrimeD7Receipt) : ℕ :=
  scaleWord (productWord (upperRoot (primeNegativeWord r.shift r.lagPower * unit)) r.negativePower) 2620 100

def PrimeD7Receipt.lengthRoot (r : PrimeD7Receipt) : ℕ := upperRoot ((unit + r.lengthPower) * unit)

def PrimeD7Receipt.checked (r : PrimeD7Receipt) (m : TerminalMoments) (p last a rhoWord : ℕ) : Bool :=
  decide (0 < r.shift) && decide (r.eta ≤ 4) &&
  decide (PowerWord (diagonalNumerator p last r.shift a) 8 r.diagonalPower) &&
  decide (PowerWord (positiveNumerator p last r.shift a) 32 r.positivePower) &&
  decide (PowerWord (negativeNumerator p last r.shift a) 32 r.negativePower) &&
  decide (PowerWord (-(r.shift:ℤ)) 8 r.lagPower) &&
  decide (PowerWord ((r.shift:ℤ)-p) 1 r.lengthPower) &&
  decide (momentNormSquare r.diagonalWord r.positiveWord r.negativeWord
    (m.wordAt r.eta) (m.wordAt (8-r.eta)) (m.wordAt (4-r.eta)) (m.wordAt (8-r.eta)) ≤ r.normRoot^2*unit^2) &&
  decide (productWord (upperRoot (rhoWord*unit)) (productWord r.lengthRoot r.normRoot) ≤ r.quote)

theorem PrimeD7Receipt.sound {r : PrimeD7Receipt} {m : TerminalMoments} {count p last a rhoWord : ℕ}
    (bank : m.checked count = true) (receipt : r.checked m p last a rhoWord = true) :
    d7MomentCharge count (value ∘ m.densityAt) (value rhoWord) (lengthFactor p r.shift)
      (diagonalPart p last r.shift a) (positivePart p last r.shift a (originalPositive r.shift))
      (negativePart p last r.shift a (min (4/3) ((2:ℝ)^(-(r.shift:ℝ)/8)+1600/(207*(r.shift:ℝ)))))
      1 (1/2) 1 ((r.eta:ℝ)/4) ≤ value r.quote := by
  simp only [checked,Bool.and_eq_true,decide_eq_true_eq] at receipt
  rcases receipt with ⟨⟨⟨⟨⟨⟨⟨⟨shiftPos,etaFits⟩,diag⟩,pos⟩,neg⟩,lag⟩,len⟩,normCheck⟩,quote⟩
  have lengthSound : lengthFactor p r.shift ≤ value r.lengthRoot := by
    apply lengthFactor_word_bound len
    exact upperRoot_spec _
  have posRoot := (sqrt_le_sqrt (primePositiveWord_sound shiftPos)).trans (rootWord_sound _)
  have negRoot := (sqrt_le_sqrt (primeNegativeWord_sound shiftPos lag)).trans (rootWord_sound _)
  have etaSound := TerminalMoments.sqrtMoment_le bank (by omega : r.eta ≤ 8)
  have major := TerminalMoments.sqrtMoment_le bank (Nat.sub_le 8 r.eta)
  have minor := TerminalMoments.sqrtMoment_le bank ((Nat.sub_le 4 r.eta).trans (by decide : 4 ≤ 8))
  rw [Nat.cast_sub (by omega : r.eta ≤ 8)] at major
  rw [Nat.cast_sub etaFits] at minor
  simp only [Nat.cast_ofNat] at major minor
  have sMajor : (2*1-(r.eta:ℝ)/4) = ((8:ℝ)-r.eta)/4 := by ring
  have sMinor : (2*(1/2)-(r.eta:ℝ)/4) = ((4:ℝ)-r.eta)/4 := by ring
  rw [←sMajor] at major
  rw [←sMinor] at minor
  have sound := d7MomentCharge_le_word (value ∘ m.densityAt)
    (a := 1) (b := 1/2) (c := 1)
    (lengthNonneg := sqrt_nonneg _) (aNonneg := by unfold diagonalPart binaryPower; positivity)
    (bNonneg := by unfold positivePart binaryPower; positivity)
    (cNonneg := by unfold negativePart binaryPower; positivity) (rootWord_sound rhoWord) lengthSound
    (diagonalPart_word_bound diag) (positivePart_word_bound pos posRoot)
    (negativePart_word_bound neg negRoot) etaSound major minor major normCheck
  exact sound.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr quote) (by positivity))

#print axioms PrimeD7Receipt.sound

end OppermannP2.D9TerminalMomentChecker

namespace OppermannP2.D9TerminalMomentChecker

open Finset Real BrunBudget BrunLag BrunRectangle D9CoarseProfile

set_option Elab.async false
set_option maxHeartbeats 2000000

theorem TerminalMoments.linear_le {m : TerminalMoments} {count : ℕ} (ok : m.checked count = true) :
    componentMoment (range count) (value ∘ m.densityAt) Nat.cast 1 ≤ value m.linearWord := by
  simp only [checked,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨fits, _⟩, bound⟩, _⟩ := ok
  have main := profileMomentWord_sound (count:=count) (slope:=4) (value ∘ m.densityAt) m.densityAt
    fits (by decide) (fun _ _ => le_rfl)
  simp only [Nat.cast_ofNat, show (4:ℝ)/4 = 1 by norm_num] at main
  exact main.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr bound) (by positivity))

open private value_nonneg unit_pos from OppermannP2.Analytic.BrunBudget
open private momentDecay_pos from OppermannP2.Analytic.D9ComponentMoments

private theorem value_le_one {w : ℕ} (hw : w ≤ unit) : value w ≤ 1 := by
  unfold value
  apply (div_le_iff₀ unit_pos).2
  rw [one_mul]
  exact Nat.cast_le.mpr hw

private theorem threeQuarter_le_sqrt {w : ℕ} (hw : w ≤ unit) :
    value w ^ (3/4:ℝ) ≤ sqrt (value w) := by
  rw [sqrt_eq_rpow]
  exact rpow_le_rpow_of_exponent_ge' (value_nonneg w) (value_le_one hw) (by norm_num) (by norm_num)

theorem TerminalMoments.threeQuarter_le {m : TerminalMoments} {count : ℕ} (ok : m.checked count = true) :
    componentMoment (range count) (fun k => value (m.densityAt k) ^ (3/4:ℝ)) Nat.cast 1 ≤
      value (m.wordAt 4) := by
  have d := ok
  simp only [checked,Bool.and_eq_true,decide_eq_true_eq] at d
  obtain ⟨_, allDensity⟩ := d
  have h := TerminalMoments.sqrtMoment_le ok (by decide : 4 ≤ 8)
  simp only [Nat.cast_ofNat, show (4:ℝ)/4 = 1 by norm_num] at h
  refine le_trans ?_ h
  unfold componentMoment
  apply sum_le_sum
  intro k hk
  have densityLe := of_decide_eq_true (List.all_eq_true.mp allDensity k (List.mem_range.mpr (mem_range.mp hk)))
  exact mul_le_mul_of_nonneg_right (threeQuarter_le_sqrt densityLe) (momentDecay_pos ..).le

structure D6Receipt where
  diagonalPower : ℕ
  positivePower : ℕ
  negativePower : ℕ
  quote : ℕ

def D6Receipt.checkPowers (r : D6Receipt) (p t a : ℕ) : Bool :=
  decide (PowerWord (diagonalNumerator p t p a) 8 r.diagonalPower) &&
  decide (PowerWord (positiveNumerator p t p a) 32 r.positivePower) &&
  decide (PowerWord (negativeNumerator p t p a) 32 r.negativePower)

private theorem D6Receipt.powers_sound {r : D6Receipt} {p t a : ℕ} (h : r.checkPowers p t a = true) :
    2.55 * binaryPower ((diagonalNumerator p t p a:ℝ)/8) ≤ value (scaleWord r.diagonalPower 255 100) ∧
    6.60 * binaryPower ((positiveNumerator p t p a:ℝ)/32) ≤ value (scaleWord r.positivePower 66 10) ∧
    27.82 * binaryPower ((negativeNumerator p t p a:ℝ)/32) ≤ value (scaleWord r.negativePower 2782 100) := by
  simp only [checkPowers,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hd,hp⟩,hn⟩ := h
  have check {num : ℤ} {den power c d : ℕ} (hden : 0 < den) (hd : 0 < d)
      (hpower : PowerWord num den power) :
      ((c:ℝ)/d) * binaryPower ((num:ℝ)/den) ≤ value (scaleWord power c d) :=
    (mul_le_mul_of_nonneg_left (powerWord_sound hden hpower) (by positivity)).trans
      (scaleWord_sound _ _ _ hd)
  refine ⟨?_,?_,?_⟩
  · simpa only [show (2.55:ℝ) = (255:ℝ)/100 by norm_num, Nat.cast_ofNat] using
      (check (c:=255) (d:=100) (by decide) (by decide) hd)
  · simpa only [show (6.60:ℝ) = (66:ℝ)/10 by norm_num, Nat.cast_ofNat] using
      (check (c:=66) (d:=10) (by decide) (by decide) hp)
  · simpa only [show (27.82:ℝ) = (2782:ℝ)/100 by norm_num, Nat.cast_ofNat] using
      (check (c:=2782) (d:=100) (by decide) (by decide) hn)

private def d6Price (rhoRoot diagonal positive negative first second third : ℕ) : ℕ :=
  productWord rhoRoot (productWord diagonal first + productWord positive second + productWord negative third)

def D6Receipt.checkOrdinary (r : D6Receipt) (m : TerminalMoments) (i last a rhoWord : ℕ) : Bool :=
  r.checkPowers last i a && decide (d6Price (upperRoot (rhoWord*unit)) (scaleWord r.diagonalPower 255 100)
    (scaleWord r.positivePower 66 10) (scaleWord r.negativePower 2782 100)
    (m.wordAt 2) m.linearWord (m.wordAt 4) ≤ r.quote)

def D6Receipt.checkPrime (r : D6Receipt) (m : TerminalMoments) (i last a rhoWord : ℕ) : Bool :=
  let rhoRoot := upperRoot (rhoWord*unit)
  let quarterRoot := upperRoot (rhoRoot*unit)
  r.checkPowers i last a && decide (d6Price rhoRoot (scaleWord r.diagonalPower 255 100)
    (productWord (scaleWord r.positivePower 66 10) rhoRoot)
    (productWord (scaleWord r.negativePower 2782 100) quarterRoot)
    (m.wordAt 4) (m.wordAt 2) (m.wordAt 4) ≤ r.quote)

theorem D6Receipt.ordinary_sound {r : D6Receipt} {m : TerminalMoments} {count i last a rhoWord : ℕ}
    (bank : m.checked count = true) (receipt : r.checkOrdinary m i last a rhoWord = true) :
    d6MomentCharge count (sqrt ∘ value ∘ m.densityAt) (value ∘ m.densityAt)
      (fun k => value (m.densityAt k)^(3/4:ℝ)) (value rhoWord)
      (2.55 * binaryPower ((diagonalNumerator last i last a:ℝ)/8))
      (6.60 * binaryPower ((positiveNumerator last i last a:ℝ)/32))
      (27.82 * binaryPower ((negativeNumerator last i last a:ℝ)/32)) (1/2) 1 1 ≤ value r.quote := by
  simp only [checkOrdinary,Bool.and_eq_true,decide_eq_true_eq] at receipt
  obtain ⟨powers, quote⟩ := receipt
  obtain ⟨hd,hp,hn⟩ := D6Receipt.powers_sound (r:=r) powers
  have first := TerminalMoments.sqrtMoment_le bank (by decide : 2 ≤ 8)
  simp only [Nat.cast_ofNat, show (2:ℝ)/4 = 1/2 by norm_num] at first
  have second := TerminalMoments.linear_le bank
  have third := TerminalMoments.threeQuarter_le bank
  have sqrtNonneg : 0 ≤ componentMoment (range count) (sqrt ∘ value ∘ m.densityAt) Nat.cast (1/2) :=
    componentMoment_nonneg _ (fun _ _ => sqrt_nonneg _) _
  have linearNonneg : 0 ≤ componentMoment (range count) (value ∘ m.densityAt) Nat.cast 1 :=
    componentMoment_nonneg _ (fun _ _ => by unfold Function.comp value; positivity) _
  have quarterNonneg : 0 ≤ componentMoment (range count) (fun k => value (m.densityAt k)^(3/4:ℝ)) Nat.cast 1 :=
    componentMoment_nonneg _ (fun _ _ => by unfold value; positivity) _
  have price := linear_moment_price_bound hd hp hn first second third (rootWord_sound rhoWord)
    sqrtNonneg linearNonneg quarterNonneg (add_nonneg
      (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (binaryPower_pos _).le) sqrtNonneg)
        (mul_nonneg (mul_nonneg (by norm_num) (binaryPower_pos _).le) linearNonneg))
      (mul_nonneg (mul_nonneg (by norm_num) (binaryPower_pos _).le) quarterNonneg))
  exact price.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr quote) (by positivity))

theorem D6Receipt.prime_sound {r : D6Receipt} {m : TerminalMoments} {count i last a rhoWord : ℕ}
    (bank : m.checked count = true) (receipt : r.checkPrime m i last a rhoWord = true) :
    d6MomentCharge count (sqrt ∘ value ∘ m.densityAt) (sqrt ∘ value ∘ m.densityAt)
      (sqrt ∘ value ∘ m.densityAt) (value rhoWord)
      (2.55 * binaryPower ((diagonalNumerator i last i a:ℝ)/8))
      (6.60 * sqrt (value rhoWord) * binaryPower ((positiveNumerator i last i a:ℝ)/32))
      (27.82 * (value rhoWord)^(1/4:ℝ) * binaryPower ((negativeNumerator i last i a:ℝ)/32)) 1 (1/2) 1 ≤
      value r.quote := by
  simp only [checkPrime,Bool.and_eq_true,decide_eq_true_eq] at receipt
  obtain ⟨powers, quote⟩ := receipt
  obtain ⟨hd,hp,hn⟩ := D6Receipt.powers_sound (r:=r) powers
  have rho := rootWord_sound rhoWord
  have quarter : (value rhoWord)^(1/4:ℝ) ≤ value (upperRoot (upperRoot (rhoWord*unit)*unit)) := by
    have eq : (value rhoWord)^(1/4:ℝ) = sqrt (sqrt (value rhoWord)) := by
      rw [sqrt_eq_rpow,sqrt_eq_rpow,←rpow_mul (by unfold value; positivity)]
      norm_num
    rw [eq]
    exact (sqrt_le_sqrt rho).trans (rootWord_sound _)
  have hp' : 6.60 * sqrt (value rhoWord) * binaryPower ((positiveNumerator i last i a:ℝ)/32) ≤
      value (productWord (scaleWord r.positivePower 66 10) (upperRoot (rhoWord*unit))) := by
    calc
      _ = (6.60 * binaryPower ((positiveNumerator i last i a:ℝ)/32)) * sqrt (value rhoWord) := by ring
      _ ≤ _ := (mul_le_mul hp rho (sqrt_nonneg _) (by unfold value; positivity)).trans (productWord_sound _ _)
  have hn' : 27.82 * (value rhoWord)^(1/4:ℝ) * binaryPower ((negativeNumerator i last i a:ℝ)/32) ≤
      value (productWord (scaleWord r.negativePower 2782 100) (upperRoot (upperRoot (rhoWord*unit)*unit))) := by
    calc
      _ = (27.82 * binaryPower ((negativeNumerator i last i a:ℝ)/32)) * (value rhoWord)^(1/4:ℝ) := by ring
      _ ≤ _ := (mul_le_mul hn quarter (by unfold value; positivity) (by unfold value; positivity)).trans
        (productWord_sound _ _)
  have first := TerminalMoments.sqrtMoment_le bank (by decide : 4 ≤ 8)
  have second := TerminalMoments.sqrtMoment_le bank (by decide : 2 ≤ 8)
  simp only [Nat.cast_ofNat, show (4:ℝ)/4 = 1 by norm_num] at first
  simp only [Nat.cast_ofNat, show (2:ℝ)/4 = 1/2 by norm_num] at second
  have nonneg (s : ℝ) : 0 ≤ componentMoment (range count) (sqrt ∘ value ∘ m.densityAt) Nat.cast s :=
    componentMoment_nonneg _ (fun _ _ => sqrt_nonneg _) _
  have price := linear_moment_price_bound hd hp' hn' first second first rho
    (nonneg _) (nonneg _) (nonneg _) (add_nonneg
      (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (binaryPower_pos _).le) (nonneg _))
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sqrt_nonneg _)) (binaryPower_pos _).le)
          (nonneg _)))
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by unfold value; positivity))
        (binaryPower_pos _).le) (nonneg _)))
  exact price.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr quote) (by positivity))

#print axioms D6Receipt.ordinary_sound
#print axioms D6Receipt.prime_sound

end OppermannP2.D9TerminalMomentChecker

namespace OppermannP2.D9TerminalMomentChecker

open Finset Real BrunBudget BrunLag BrunRectangle D9CoarseProfile
open private upperRoot_spec from OppermannP2.Analytic.BrunBudget

set_option Elab.async false
set_option maxHeartbeats 2000000

structure OrdinaryD7Receipt where
  shift : ℕ
  eta : ℕ
  diagonalPower : ℕ
  positivePower : ℕ
  negativePower : ℕ
  lengthPower : ℕ
  normRoot : ℕ
  quote : ℕ

def OrdinaryD7Receipt.diagonalWord (r : OrdinaryD7Receipt) : ℕ := scaleWord r.diagonalPower 255 100

def OrdinaryD7Receipt.positiveWord (r : OrdinaryD7Receipt) : ℕ :=
  scaleWord (productWord (upperRoot (ordinaryPositiveWord*unit)) r.positivePower) 972 100

def OrdinaryD7Receipt.negativeWord (r : OrdinaryD7Receipt) : ℕ :=
  scaleWord (productWord (upperRoot (ordinaryNegativeWord*unit)) r.negativePower) 2620 100

def OrdinaryD7Receipt.lengthRoot (r : OrdinaryD7Receipt) : ℕ := upperRoot ((unit+r.lengthPower)*unit)

def OrdinaryD7Receipt.checked (r : OrdinaryD7Receipt) (m : TerminalMoments) (i last a count rhoWord : ℕ) : Bool :=
  decide (2 ≤ r.eta) && decide (r.eta ≤ 6) &&
  decide (PowerWord (diagonalNumerator last i r.shift a) 8 r.diagonalPower) &&
  decide (PowerWord (positiveNumerator last i r.shift a) 32 r.positivePower) &&
  decide (PowerWord (negativeNumerator last i r.shift a) 32 r.negativePower) &&
  decide (PowerWord ((r.shift:ℤ)-(last+1-count:ℕ)) 1 r.lengthPower) &&
  decide (momentNormSquare r.diagonalWord r.positiveWord r.negativeWord
    (m.wordAt r.eta) (m.wordAt (8-r.eta)) (m.wordAt (6-r.eta)) (m.wordAt (10-r.eta)) ≤ r.normRoot^2*unit^2) &&
  decide (productWord (upperRoot (rhoWord*unit)) (productWord r.lengthRoot r.normRoot) ≤ r.quote)

theorem OrdinaryD7Receipt.sound {r : OrdinaryD7Receipt} {m : TerminalMoments} {count i last a rhoWord : ℕ}
    (bank : m.checked count = true) (receipt : r.checked m i last a count rhoWord = true) :
    d7MomentCharge count (value ∘ m.densityAt) (value rhoWord) (lengthFactor (last+1-count) r.shift)
      (diagonalPart last i r.shift a) (positivePart last i r.shift a (4/15))
      (negativePart last i r.shift a (4/3)) 1 (3/4) (5/4) ((r.eta:ℝ)/4) ≤ value r.quote := by
  simp only [checked,Bool.and_eq_true,decide_eq_true_eq] at receipt
  rcases receipt with ⟨⟨⟨⟨⟨⟨⟨etaMin,etaMax⟩,diag⟩,pos⟩,neg⟩,len⟩,normCheck⟩,quote⟩
  have lengthSound : lengthFactor (last+1-count) r.shift ≤ value r.lengthRoot := by
    apply lengthFactor_word_bound len
    exact upperRoot_spec _
  have posRoot := (sqrt_le_sqrt ordinary_lag_words.1).trans (rootWord_sound _)
  have negRoot := (sqrt_le_sqrt ordinary_lag_words.2).trans (rootWord_sound _)
  have etaSound := TerminalMoments.sqrtMoment_le bank (by omega : r.eta ≤ 8)
  have diagMoment := TerminalMoments.sqrtMoment_le bank (by omega : 8-r.eta ≤ 8)
  have posMoment := TerminalMoments.sqrtMoment_le bank (by omega : 6-r.eta ≤ 8)
  have negMoment := TerminalMoments.sqrtMoment_le bank (by omega : 10-r.eta ≤ 8)
  rw [Nat.cast_sub (by omega : r.eta ≤ 8)] at diagMoment
  rw [Nat.cast_sub etaMax] at posMoment
  rw [Nat.cast_sub (by omega : r.eta ≤ 10)] at negMoment
  simp only [Nat.cast_ofNat] at diagMoment posMoment negMoment
  have diagRate : 2*1-(r.eta:ℝ)/4 = ((8:ℝ)-r.eta)/4 := by ring
  have posRate : 2*(3/4)-(r.eta:ℝ)/4 = ((6:ℝ)-r.eta)/4 := by ring
  have negRate : 2*(5/4)-(r.eta:ℝ)/4 = ((10:ℝ)-r.eta)/4 := by ring
  rw [←diagRate] at diagMoment
  rw [←posRate] at posMoment
  rw [←negRate] at negMoment
  have sound := d7MomentCharge_le_word (value ∘ m.densityAt)
    (a := 1) (b := 3/4) (c := 5/4)
    (lengthNonneg := sqrt_nonneg _) (aNonneg := by unfold diagonalPart binaryPower; positivity)
    (bNonneg := by unfold positivePart binaryPower; positivity)
    (cNonneg := by unfold negativePart binaryPower; positivity) (rootWord_sound rhoWord) lengthSound
    (diagonalPart_word_bound diag) (positivePart_word_bound pos posRoot)
    (negativePart_word_bound neg negRoot) etaSound diagMoment posMoment negMoment normCheck
  exact sound.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr quote) (by positivity))

#print axioms OrdinaryD7Receipt.sound

end OppermannP2.D9TerminalMomentChecker
