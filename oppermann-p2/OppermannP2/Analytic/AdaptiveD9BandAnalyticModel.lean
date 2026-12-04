import OppermannP2.Analytic.AdaptiveD9BandRounding
import OppermannP2.Analytic.D9AffineDecay
import OppermannP2.Analytic.AdaptiveD9IntegratedMarker
import OppermannP2.Analytic.AdaptiveD9BandMarked

/-! Convexity of the unrounded weighted spatial modes used in a parity chord. -/

namespace OppermannP2.BrunBudget

open Real Finset
open D9Terminal (convexOn_affine_decay convexOn_sqrt_sum_squares)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0

noncomputable def powerAt (exponent : ℤ) (slope : ℕ) (height : ℝ) : ℝ :=
  (unit:ℝ)*binaryPower ((exponent:ℝ)/32)*exp (-(slope:ℝ)*log 2*height/32)

/-- The three D6 and D7 powers use normalized slopes 4, 3 and 5, and D5's
quadratic branch uses slope 8. -/
theorem powerAt_shift (exponent : ℤ) (slope height : ℕ) :
    powerAt exponent slope height = (unit:ℝ)*binaryPower (((exponent-(slope*height:ℕ):ℤ):ℝ)/32) := by
  have mode : exp (-(slope:ℝ)*log 2*(height:ℝ)/32) = binaryPower (-(slope:ℝ)*(height:ℝ)/32) := by
    unfold binaryPower
    rw [rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
    congr 1
    ring
  unfold powerAt
  rw [mode,mul_assoc]
  unfold binaryPower
  rw [←rpow_add (by norm_num : (0:ℝ)<2)]
  push_cast
  congr 1
  congr 1
  ring

/-- The repriced words in the fixed rectangle use exactly the three decay
rates of the model, irrespective of which normalized power bank is used. -/
theorem rectanglePowers_envelope (power : ℤ→ℕ)
    (tight : ∀ m, WordEnvelope (power m) ((unit:ℝ)*binaryPower ((m:ℝ)/32)) 1)
    (p t j anchor height : ℕ) :
    let words := AdaptiveD9RepricedCells.methodPowers power p t j (anchor+height)
    WordEnvelope words.diagonal (powerAt (diagonalNumerator p t j anchor*4) 4 height) 1 ∧
    WordEnvelope words.positive (powerAt (positiveNumerator p t j anchor) 3 height) 1 ∧
    WordEnvelope words.negative (powerAt (negativeNumerator p t j anchor) 5 height) 1 := by
  have diag : diagonalNumerator p t j (anchor+height)*4=diagonalNumerator p t j anchor*4-(4*height:ℕ) := by
    simp only [diagonalNumerator,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    omega
  have pos : positiveNumerator p t j (anchor+height)=positiveNumerator p t j anchor-(3*height:ℕ) := by
    simp only [positiveNumerator,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    omega
  have neg : negativeNumerator p t j (anchor+height)=negativeNumerator p t j anchor-(5*height:ℕ) := by
    simp only [negativeNumerator,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    omega
  simp only [AdaptiveD9RepricedCells.methodPowers,powerAt_shift]
  rw [←diag,←pos,←neg]
  exact ⟨tight _,tight _,tight _⟩

theorem convex_weighted_powerAt (exponent : ℤ) (slope : ℕ) {A B c : ℝ}
    (bp : 0 ≤ B) (sp : 0 < slope) (factor : 0 ≤ c)
    (room : 2*B ≤ ((slope:ℝ)*log 2/32)*A) :
    ConvexOn ℝ (Set.Ici 0) (fun x => (A+B*x)*(c*powerAt exponent slope x)) := by
  have rate : 0 < (slope:ℝ)*log 2/32 := by
    have positive : (0:ℝ)<slope := by exact_mod_cast sp
    exact div_pos (mul_pos positive (log_pos (by norm_num))) (by norm_num)
  have raw := convexOn_affine_decay bp rate room
  have k : 0 ≤ c*((unit:ℝ)*binaryPower ((exponent:ℝ)/32)) := by unfold binaryPower; positivity
  apply (raw.smul k).congr
  intro t _
  simp only [powerAt,smul_eq_mul]
  rw [show -((slope:ℝ)*log 2/32)*t=-(slope:ℝ)*log 2*t/32 by ring]
  ring

/-- A D7 Euclidean norm can absorb the same affine mark weight in each of
its fixed modes. Their convexity then gives the common parity chord. -/
theorem convex_weighted_norm {ι : Type*} (terms : Finset ι)
    (exponent : ι→ℤ) (slope : ι→ℕ) (coefficient : ι→ℝ) {A B : ℝ}
    (ap : 0 ≤ A) (bp : 0 ≤ B)
    (legal : ∀ i∈terms, 0 < slope i ∧ 0 ≤ coefficient i ∧ 2*B ≤ ((slope i:ℝ)*log 2/32)*A) :
    ConvexOn ℝ (Set.Ici 0)
      (fun t => (A+B*t)*sqrt (∑ i∈terms, (coefficient i*powerAt (exponent i) (slope i) t)^2)) := by
  let f := fun i t => (A+B*t)*(coefficient i*powerAt (exponent i) (slope i) t)
  have individual (i : ι) (live : i∈terms) : ConvexOn ℝ (Set.Ici 0) (f i) :=
    convex_weighted_powerAt (exponent i) (slope i) bp (legal i live).1 (legal i live).2.1 (legal i live).2.2
  have positive (i : ι) (live : i∈terms) (t : ℝ) (tp : 0 ≤ t) : 0 ≤ f i t := by
    have coeff := (legal i live).2.1
    unfold f powerAt binaryPower
    positivity
  apply (convexOn_sqrt_sum_squares terms f individual positive).congr
  intro t tp
  have scale : 0 ≤ A+B*t := add_nonneg ap (mul_nonneg bp (Set.mem_Ici.mp tp))
  simp only [f,mul_pow,←Finset.mul_sum,sqrt_mul (sq_nonneg (A+B*t)),sqrt_sq scale]

open FineD9 (markedBitLo markedBitHi)
open AdaptiveD9IntegratedMarkMass (baseWord word_eq_base)

noncomputable def harmonicModel (Z i e : ℕ) (Y : ℝ) : ℝ :=
  let a := markedBitLo Z i
  let b := 16*(i+1)
  max 0 (Y*(baseWord unit a b:ℝ)-((unit*(b-a):ℕ):ℝ)/4)*((unit+e:ℕ):ℝ)/unit

theorem harmonic_envelope {Z Y i e : ℕ} (yp : 0 < Y) (inside : 4*(i+1) ≤ Y) :
    WordEnvelope (Y*AdaptiveD9IntegratedMarker.harmonic Z Y i e) (harmonicModel Z i e Y)
      ((Y:ℝ)*((unit+e:ℕ)/ (unit:ℝ)+1)) := by
  let a := markedBitLo Z i
  let b := 16*(i+1)
  have cut : markedBitHi Y i=b := by
    unfold markedBitHi b
    rw [min_eq_right (by omega)]
  unfold AdaptiveD9IntegratedMarker.harmonic
  rw [cut,word_eq_base]
  have bound := clear_harmonic (baseWord unit a b) (unit*(b-a)) (unit+e) Y yp
  simpa only [harmonicModel,a,b,AdaptiveProfileSeeds.profileProduct,productWord,ceilDiv,LegendreP2.Elementary.up,
    LegendreP2.Grid.Q,HalfTable.scale,mul_div_assoc] using bound

theorem convex_harmonic_affine (Z i e : ℕ) (A B : ℝ) :
    ConvexOn ℝ (Set.Ici 0) (fun t => harmonicModel Z i e (A+B*t)) := by
  let a := markedBitLo Z i
  let b := 16*(i+1)
  let f := fun t => (A+B*t)*(baseWord unit a b:ℝ)-((unit*(b-a):ℕ):ℝ)/4
  have affine : ConvexOn ℝ (Set.Ici 0) f := by
    refine ⟨convex_Ici _,?_⟩
    intro x hx y hy l r ll rr total
    simp only [smul_eq_mul,f]
    have affine_total : l*((A+B*x)*(baseWord unit a b:ℝ)-((unit*(b-a):ℕ):ℝ)/4)+
        r*((A+B*y)*(baseWord unit a b:ℝ)-((unit*(b-a):ℕ):ℝ)/4) =
        (A+B*(l*x+r*y))*(baseWord unit a b:ℝ)-((unit*(b-a):ℕ):ℝ)/4 := by
      linear_combination (A*(baseWord unit a b:ℝ)-((unit*(b-a):ℕ):ℝ)/4)*total
    exact affine_total.ge
  have positive := (convexOn_const (c:=0) (convex_Ici (0:ℝ))).sup affine
  have fac : 0 ≤ ((unit+e:ℕ):ℝ)/unit := by positivity
  apply (positive.smul fac).congr
  intro t _
  simp only [harmonicModel,f,a,b,Pi.sup_apply,smul_eq_mul]
  ring

open WeightedMarkedRectangle (primeWord modulusWord)
open WeightedMarkedCell (Method)
open AdaptiveD9RepricedCells (withPower methodPowers)

private noncomputable def modelD6At (p t anchor d l r : ℕ) (x : ℝ) : ℝ :=
  weightedD6Model d l r (powerAt (diagonalNumerator p t p anchor*4) 4 x)
    (powerAt (positiveNumerator p t p anchor) 3 x) (powerAt (negativeNumerator p t p anchor) 5 x)

private noncomputable def modelD7At (p t j anchor length pos neg l r : ℕ) (x : ℝ) : ℝ :=
  weightedD7Model length pos neg l r (powerAt (diagonalNumerator p t j anchor*4) 4 x)
    (powerAt (positiveNumerator p t j anchor) 3 x) (powerAt (negativeNumerator p t j anchor) 5 x)

/-- Unrounded analytic price of the selected D5, D6 or D7 shape. The D5
quadratic branch is a valid upper envelope even when the dynamic minimum
could instead choose its linear branch. -/
noncomputable def markedCellModel (power : ℤ→ℕ) (anchor i r density : ℕ) (x : ℝ) : Method→ℝ
  | .early => 1
  | .direct .. => powerAt (WeightedMarkedD5.exponentNumerator anchor i r*8) 8 x*(152/99)*
      ((productWord (primeWord i) density:ℝ)/unit)
  | .completeModulus _ => modelD6At r i anchor density (primeWord i) (modulusWord r density) x
  | .completePrime _ => modelD6At i r anchor (primeWord i) (modulusWord r density) (primeWord i) x
  | .truncateModulus j _ => modelD7At r i j anchor (power (((j:ℤ)-r)*32)) ordinaryPositiveWord ordinaryNegativeWord
      (modulusWord r density) (primeWord i) x
  | .truncatePrime j lag _ => modelD7At i r j anchor (power (((j:ℤ)-i)*32)) (primePositiveWord j) (primeNegativeWord j lag)
      (primeWord i) (modulusWord r density) x

noncomputable def markedCellSlack (power : ℤ→ℕ) (i r density : ℕ) : Method→ℝ
  | .early => 0
  | .direct .. => ((152/99+1):ℝ)*((productWord (primeWord i) density:ℝ)/unit)+1
  | .completeModulus _ => weightedD6Slack density (primeWord i) (modulusWord r density) 1 1 1
  | .completePrime _ => weightedD6Slack (primeWord i) (modulusWord r density) (primeWord i) 1 1 1
  | .truncateModulus j _ => weightedD7Slack (power (((j:ℤ)-r)*32)) ordinaryPositiveWord ordinaryNegativeWord
      (modulusWord r density) (primeWord i) 1 1 1
  | .truncatePrime j lag _ => weightedD7Slack (power (((j:ℤ)-i)*32)) (primePositiveWord j) (primeNegativeWord j lag)
      (primeWord i) (modulusWord r density) 1 1 1

theorem markedCell_upper (power : ℤ→ℕ)
    (tight : ∀ m, WordEnvelope (power m) ((unit:ℝ)*binaryPower ((m:ℝ)/32)) 1)
    (anchor height i r density : ℕ) (shape : Method) :
    ((withPower power (anchor+height) i r shape).word i r density:ℝ) ≤
      markedCellModel power anchor i r density height shape+markedCellSlack power i r density shape := by
  cases shape with
  | early => simp [withPower,Method.word,markedCellModel,markedCellSlack]
  | direct first second =>
    let m := WeightedMarkedD5.exponentNumerator (anchor+height) i r
    have shift : WeightedMarkedD5.exponentNumerator anchor i r*8-(8*height:ℕ)=m*8 := by
      simp only [m,WeightedMarkedD5.exponentNumerator,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
      omega
    have raw := tight (m*8)
    have envelope := ((raw.scaled 152 99 (by decide)).constant_product (productWord (primeWord i) density)).above
    simp only [markedCellModel,markedCellSlack,powerAt_shift,shift]
    apply le_trans _ (by simpa only [Nat.cast_ofNat,one_mul] using envelope)
    apply Nat.cast_le.mpr
    unfold withPower Method.word WeightedMarkedD5.word productWord ceilDiv
    exact Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right
      (Nat.mul_le_mul_left _ (min_le_right ..)) _) _)
  | completeModulus _ =>
    obtain ⟨d,p,n⟩ := rectanglePowers_envelope power tight r i r anchor height
    exact (weightedD6_envelope d p n density (primeWord i) (modulusWord r density)).above
  | completePrime _ =>
    obtain ⟨d,p,n⟩ := rectanglePowers_envelope power tight i r i anchor height
    exact (weightedD6_envelope d p n (primeWord i) (modulusWord r density) (primeWord i)).above
  | truncateModulus j _ =>
    obtain ⟨d,p,n⟩ := rectanglePowers_envelope power tight r i j anchor height
    exact (weightedD7_envelope d p n ordinaryPositiveWord ordinaryNegativeWord (modulusWord r density) (primeWord i)).above
  | truncatePrime j lag _ =>
    obtain ⟨d,p,n⟩ := rectanglePowers_envelope power tight i r j anchor height
    exact (weightedD7_envelope d p n (primePositiveWord j) (primeNegativeWord j lag) (primeWord i) (modulusWord r density)).above

private theorem roomFor {A B : ℝ} (ap : 0 ≤ A) (room : 2*B ≤ (3*log 2/32)*A) {s : ℕ} (sl : 3 ≤ s) :
    2*B ≤ ((s:ℝ)*log 2/32)*A := by
  have sc : (3:ℝ) ≤ s := by exact_mod_cast sl
  have logPos : 0 ≤ log (2:ℝ) := (log_pos (by norm_num)).le
  exact room.trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right sc logPos) (by norm_num)) ap)

private theorem modelD6_convex (p t anchor density l r : ℕ) {A B : ℝ}
    (ap : 0 ≤ A) (bp : 0 ≤ B) (room : 2*B ≤ (3*log 2/32)*A) :
    ConvexOn ℝ (Set.Ici 0) (fun x => (A+B*x)*modelD6At p t anchor density l r x) := by
  let O := (upperRoot (productWord l r*unit):ℝ)/unit
  let R := (upperRoot (density*unit):ℝ)/unit
  let S := (upperRoot (upperRoot (density*unit)*unit):ℝ)/unit
  let x := (255/100:ℝ)*O*(80/100)
  let y := (66/10:ℝ)*R*O*(80/100)
  let z := (2782/100:ℝ)*S*O*(80/100)
  have part₀ := convex_weighted_powerAt (diagonalNumerator p t p anchor*4) 4 bp (by decide)
    (c:=x) (by unfold x O; positivity) (roomFor ap room (by decide))
  have part₁ := convex_weighted_powerAt (positiveNumerator p t p anchor) 3 bp (by decide)
    (c:=y) (by unfold y O R; positivity) room
  have part₂ := convex_weighted_powerAt (negativeNumerator p t p anchor) 5 bp (by decide)
    (c:=z) (by unfold z O S; positivity) (roomFor ap room (by decide))
  apply ((part₀.add part₁).add part₂).congr
  intro _ _
  simp only [Pi.add_apply,modelD6At,weightedD6Model,x,y,z,O,R,S]
  ring

private theorem modelD7_convex (p t j anchor length pos neg l r : ℕ) {A B : ℝ}
    (ap : 0 ≤ A) (bp : 0 ≤ B) (room : 2*B ≤ (3*log 2/32)*A) :
    ConvexOn ℝ (Set.Ici 0) (fun x => (A+B*x)*modelD7At p t j anchor length pos neg l r x) := by
  let O := (upperRoot (productWord l r*unit):ℝ)/unit
  let L := (upperRoot ((unit+length)*unit):ℝ)/unit
  let R := (upperRoot (pos*unit):ℝ)/unit
  let S := (upperRoot (neg*unit):ℝ)/unit
  let modes : Fin 3→ℤ := ![diagonalNumerator p t j anchor*4,positiveNumerator p t j anchor,negativeNumerator p t j anchor]
  let rates : Fin 3→ℕ := ![4,3,5]
  let factors : Fin 3→ℝ := ![255/100,R*(972/100),S*(2620/100)]
  have legal (i : Fin 3) (_ : i∈(univ:Finset (Fin 3))) :
      0 < rates i ∧ 0 ≤ factors i ∧ 2*B ≤ ((rates i:ℝ)*log 2/32)*A := by
    have enough : 3 ≤ rates i := by fin_cases i <;> decide
    have fp : 0 ≤ factors i := by fin_cases i <;> simp [factors,R,S] <;> positivity
    exact ⟨by omega,fp,roomFor ap room enough⟩
  have model := convex_weighted_norm univ modes rates factors ap bp legal
  have outside : 0 ≤ L*O*(77/100) := by unfold L O; positivity
  apply (model.smul outside).congr
  intro x _
  simp only [smul_eq_mul,Fin.sum_univ_three,modelD7At,weightedD7Model,L,O]
  have term₀ : factors 0*powerAt (modes 0) (rates 0) x=
      powerAt (diagonalNumerator p t j anchor*4) 4 x*(255/100) := by dsimp [modes,rates,factors]; ring
  have term₁ : factors 1*powerAt (modes 1) (rates 1) x=
      powerAt (positiveNumerator p t j anchor) 3 x*R*(972/100) := by dsimp [modes,rates,factors]; ring
  have term₂ : factors 2*powerAt (modes 2) (rates 2) x=
      powerAt (negativeNumerator p t j anchor) 5 x*S*(2620/100) := by dsimp [modes,rates,factors]; ring
  rw [term₀,term₁,term₂]
  dsimp only [R,S]
  ring

theorem markedCell_weighted_convex (power : ℤ→ℕ) (anchor i r density : ℕ) (shape : Method) {A B : ℝ}
    (ap : 0 ≤ A) (bp : 0 ≤ B) (room : 2*B ≤ (3*log 2/32)*A) :
    ConvexOn ℝ (Set.Ici 0) (fun x => (A+B*x)*markedCellModel power anchor i r density x shape) := by
  cases shape with
  | early =>
    refine ⟨convex_Ici _,?_⟩
    intro x xx y yy l r ll rr total
    simp only [markedCellModel,mul_one,smul_eq_mul]
    apply le_of_eq
    linear_combination -A*total
  | direct first second =>
    let c := (152/99:ℝ)*((productWord (primeWord i) density:ℝ)/unit)
    have term := convex_weighted_powerAt (WeightedMarkedD5.exponentNumerator anchor i r*8) 8 bp
      (by decide) (c:=c) (by unfold c; positivity) (roomFor ap room (by decide))
    apply term.congr
    intro t _
    simp only [markedCellModel,c]
    ring
  | completeModulus _ => exact modelD6_convex r i anchor density (primeWord i) (modulusWord r density) ap bp room
  | completePrime _ => exact modelD6_convex i r anchor (primeWord i) (modulusWord r density) (primeWord i) ap bp room
  | truncateModulus j _ =>
    exact modelD7_convex r i j anchor _ ordinaryPositiveWord ordinaryNegativeWord (modulusWord r density) (primeWord i) ap bp room
  | truncatePrime j lag _ =>
    exact modelD7_convex i r j anchor _ (primePositiveWord j) (primeNegativeWord j lag) (primeWord i) (modulusWord r density) ap bp room

#print axioms powerAt_shift
#print axioms rectanglePowers_envelope
#print axioms convex_weighted_powerAt
#print axioms convex_weighted_norm
#print axioms harmonic_envelope
#print axioms convex_harmonic_affine
#print axioms markedCell_upper
#print axioms markedCell_weighted_convex

end OppermannP2.BrunBudget
