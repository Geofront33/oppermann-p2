import OppermannP2.Analytic.HighMarkedSpatial

/-! Spatial charges at heights 3589 through 3591 using the checked choices
of modulus levels, split points, and axes from height 3592. -/

namespace OppermannP2.HighMarkedSpatial3591

open Finset Real BrunBudget HighMarkedRosser HighMarkedModes HighMarkedModesSound
open LegendreP2.DyadicPrimeMass (Theta4 boundary)
open HalfTable (halfTableVolume quarterPrefix)
open BrunMarkedAdapter (sieveSign sieveSign_abs_le)
open private HighMarkedFirstRectangle.abs_weight HighMarkedFirstRectangle.trivial_count
  HighMarkedFirstRectangle.binary_cap HighMarkedFirstRectangle.binary_neg
  from OppermannP2.Analytic.HighMarkedFirstRectangle
open private HighMarkedSpatial.mark HighMarkedSpatial.moduli HighMarkedSpatial.bin
  HighMarkedSpatial.prime_box HighMarkedSpatial.modulus_box HighMarkedSpatial.covered HighMarkedSpatial.cost
  from OppermannP2.Analytic.HighMarkedSpatial

attribute [local irreducible] HighMarkedHarmonic.mainWord DyadicBandNoPairs.markMass

noncomputable section

set_option Elab.async false
set_option exponentiation.threshold 16384
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

private theorem binary_le (x y : ℝ) (h : x ≤ y) : binaryPower x ≤ binaryPower y :=
  Real.rpow_le_rpow_of_exponent_le (by norm_num) h

private def growth (h : ℕ) : ℝ := if h = 3589 then 37/10 else if h = 3590 then 12/5 else 8/5
private def d6Cap (h : ℕ) : ℕ := if h = 3589 then 6500 else if h = 3590 then 4500 else 3000
private def d7Cap (h : ℕ) : ℕ := if h = 3589 then 5550 else if h = 3590 then 3600 else 2400
private def standardTailCap (h : ℕ) : ℕ := if h = 3590 then 5400 else 3600

private abbrev cheapWith (i j : ℕ) :=
  let e := (j+3)/4-3
  D6 i e ∨ D6 e i ∨ D7 i e i

private abbrev cheapMode (i : ℕ) := cheapWith i (HighMarkedHarmonic.level i)

private def tailCap (h i : ℕ) : ℕ :=
  if h = 3589 then if cheapMode i then 6500 else 8325 else standardTailCap h

private def prefixExtra (h : ℕ) : ℕ := if h = 3589 then 3 else if h = 3590 then 1 else 0
private def summedTail (h i : ℕ) : ℕ :=
  if h = 3589 then if cheapMode i then 22750 else 29138 else 4*standardTailCap h

private def normalizedCap (h i : ℕ) : ℕ := 1416+prefixExtra h+summedTail h i

private def blockWord (h i : ℕ) : ℕ :=
  if h = 3589 then if cheapMode i then 21518145 else 27205509 else
    if h = 3590 then 20492496 else 14092056

/-- Every component grows by at most this common factor after moving the anchor. -/
private theorem height_factor {h : ℕ} (band : h=3589 ∨ h=3590 ∨ h=3591) :
    binaryPower ((3592-(h:ℝ))*5/8) ≤ growth h := by
  have hp : binaryPower ((3592-(h:ℝ))*5/8)^8 = (2:ℝ)^((3592-h)*5) := by
    unfold binaryPower
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2)]
    rcases band with rfl | rfl | rfl <;> norm_num [Real.rpow_natCast]
  have gp : 0 ≤ growth h := by rcases band with rfl | rfl | rfl <;> norm_num [growth]
  apply (pow_le_pow_iff_left₀ (binaryPower_pos _).le gp (by decide : (8:ℕ) ≠ 0)).mp
  rw [hp]
  rcases band with rfl | rfl | rfl <;> norm_num [growth]

private theorem shifted_power {h : ℕ} (band : h=3589 ∨ h=3590 ∨ h=3591) (k : ℕ) {x δ : ℝ}
    (bound : x ≤ δ+(-(k:ℝ)+(3592-(h:ℝ))*5/8)) :
    binaryPower x ≤ binaryPower δ*(growth h*(1/2^k)) := by
  refine (HighMarkedFirstRectangle.binary_cap bound).trans
    (mul_le_mul_of_nonneg_left ?_ (binaryPower_pos δ).le)
  rw [show binaryPower (-(k:ℝ)+(3592-(h:ℝ))*5/8) =
    binaryPower (-(k:ℝ))*binaryPower ((3592-(h:ℝ))*5/8) from Real.rpow_add (by norm_num) _ _,
    HighMarkedFirstRectangle.binary_neg, mul_comm (1 / (2:ℝ)^k)]
  exact mul_le_mul_of_nonneg_right (height_factor band) (by positivity)

private theorem shifted_endpoint {h : ℕ} (band : h=3589 ∨ h=3590 ∨ h=3591) (k : ℕ) {x : ℝ}
    (bound : x ≤ -(k:ℝ)+(3592-(h:ℝ))*5/8) : binaryPower x ≤ growth h*(1/2^k) := by
  have raw := shifted_power band k (δ := 0) (show x ≤ 0+(-(k:ℝ)+(3592-(h:ℝ))*5/8) by rwa [zero_add])
  simpa only [show binaryPower 0 = 1 from Real.rpow_zero _,one_mul] using raw

/-- Unshifted D6. Here the ordinary or expanded axis can be the one
whose bit drops from its endpoint. -/
private theorem d6_cell {n A p t P T r last h : ℕ}
    (band : h=3589 ∨ h=3590 ∨ h=3591)
    (hn : 1999 ≤ n) (hA : A=n^2 ∨ A=n*(n+1)) (score : (2:ℕ)^(4*h) ≤ (n^2+2*n)^4)
    (hr : r ≤ last)
    (axes : (p=P ∧ t=r ∧ T=last) ∨ (p=r ∧ P=last ∧ t=T))
    (mode : D6 P T) (M B : Finset ℕ) (w c : ℕ → ℝ)
    (mbox : M ⊆ Ico (2^t) (2*2^t)) (bbox : B ⊆ Ico (2^p) (2*2^p))
    (mw : ∀ m ∈ M, |w m| ≤ 1) (bc : ∀ q ∈ B, |c q| ≤ 1) :
    |halfTentRectangle n A M B w c|/sqrt ((n:ℝ)^2+2*n) ≤
      value (d6Cap h)*binaryPower (((r:ℝ)-last)/2) := by
  let δ := ((r:ℝ)-last)/2
  obtain ⟨d0,d1,d2⟩ := mode
  have e0 : (((diagonalNumerator P T P 14368):ℤ):ℝ) ≤ -280 := by exact_mod_cast d0
  have e1 : (((positiveNumerator P T P 14368):ℤ):ℝ) ≤ -1216 := by exact_mod_cast d1
  have e2 : (((negativeNumerator P T P 14368):ℤ):ℝ) ≤ -1216 := by exact_mod_cast d2
  have rle : (r:ℝ) ≤ last := Nat.cast_le.mpr hr
  have hH : (h:ℝ) ≤ 3592 := by rcases band with rfl | rfl | rfl <;> norm_num
  have a0 : (((diagonalNumerator p t p (4*h)):ℤ):ℝ)/8 ≤ δ + ((-(35:ℕ):ℝ) + (3592-(h:ℝ))*5/8) := by
    rcases axes with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
      dsimp only [diagonalNumerator,δ] at e0 ⊢ <;> push_cast at e0 ⊢ <;> linarith
  have a1 : (((positiveNumerator p t p (4*h)):ℤ):ℝ)/32 ≤ δ + ((-(38:ℕ):ℝ) + (3592-(h:ℝ))*5/8) := by
    rcases axes with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
      dsimp only [positiveNumerator,δ] at e1 ⊢ <;> push_cast at e1 ⊢ <;> linarith
  have a2 : (((negativeNumerator p t p (4*h)):ℤ):ℝ)/32 ≤ δ + ((-(38:ℕ):ℝ) + (3592-(h:ℝ))*5/8) := by
    rcases axes with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
      dsimp only [negativeNumerator,δ] at e2 ⊢ <;> push_cast at e2 ⊢ <;> linarith
  have raw := BrunD6Budget.normalized (a := (4*h)) hn hA score M B w c mbox bbox mw bc
    (show 0 ≤ (1:ℝ) by norm_num) (show 0 ≤ (1:ℝ) by norm_num) (HighMarkedFirstRectangle.trivial_count mbox) (HighMarkedFirstRectangle.trivial_count bbox)
  simp only [mul_one,Real.sqrt_one,Real.one_rpow,one_mul] at raw
  refine raw.trans ((add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (shifted_power band 35 a0) (by norm_num : (0:ℝ)≤2.55))
    (mul_le_mul_of_nonneg_left (shifted_power band 38 a1) (by norm_num : (0:ℝ)≤6.60)))
    (mul_le_mul_of_nonneg_left (shifted_power band 38 a2) (by norm_num : (0:ℝ)≤27.82))).trans ?_)
  change _ ≤ value (d6Cap h)*binaryPower δ
  calc
    _ = (growth h*(2.55*(1/2^35)+(6.60+27.82)*(1/2^38)))*binaryPower δ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by rcases band with rfl | rfl | rfl <;> norm_num [growth,d6Cap,value,unit]) (binaryPower_pos _).le

/-- Standard D7 with the universal, unweighted lag counts. -/
private theorem d7_cell {n A p t b h : ℕ} (hn : 1999 ≤ n) (hA : A=n^2 ∨ A=n*(n+1))
    (score : (2:ℕ)^(4*h) ≤ (n^2+2*n)^4) (hb : b ≤ p)
    (M B : Finset ℕ) (w c : ℕ → ℝ)
    (mbox : M ⊆ Ico (2^t) (2*2^t)) (bbox : B ⊆ Ico (2^p) (2*2^p))
    (mw : ∀ m ∈ M, |w m| ≤ 1) (bc : ∀ q ∈ B, |c q| ≤ 1) :
    |halfTentRectangle n A M B w c|/sqrt ((n:ℝ)^2+2*n) ≤
      lengthFactor p b*sqrt (diagonalPart p t b (4*h)^2 +
        positivePart p t b (4*h) (4/15)^2 + negativePart p t b (4*h) (4/3)^2) := by
  have raw := halfTent_D7_quarter_score (a := (4*h)) hn hA hb score M B w c mbox bbox mw bc
    (show 0 ≤ (1:ℝ) by norm_num) (show 0 ≤ (1:ℝ) by norm_num)
    (show 0 ≤ (4/15:ℝ) by norm_num) (show 0 ≤ (4/3:ℝ) by norm_num)
    (HighMarkedFirstRectangle.trivial_count mbox) (HighMarkedFirstRectangle.trivial_count bbox)
    (fun _ _ => (BrunRectangle.ordinary_lag_budgets (R := 2^b) (by positivity)).1)
    (fun _ _ => (BrunRectangle.ordinary_lag_budgets (R := 2^b) (by positivity)).2)
  simpa only [mul_one,Real.sqrt_one,one_mul] using raw

/-- The D7 geometric sum can start from this common endpoint cap. -/
private theorem d7_endpoint {p t limit h : ℕ} (band : h=3589 ∨ h=3590 ∨ h=3591) (mode : D7 p t limit) :
    let b := shift p t
    lengthFactor p b*sqrt (diagonalPart p t b (4*h)^2 +
        positivePart p t b (4*h) (4/15)^2 + negativePart p t b (4*h) (4/3)^2) ≤ value (d7Cap h) := by
  intro b
  obtain ⟨bp,bl,d0,d1,d2⟩ := mode
  change b ≤ p at bp
  have e0 : (((diagonalNumerator p t b 14368):ℤ):ℝ) ≤ -304 := by exact_mod_cast d0
  have e1 : (((positiveNumerator p t b 14368):ℤ):ℝ) ≤ -1216 := by exact_mod_cast d1
  have e2 : (((negativeNumerator p t b 14368):ℤ):ℝ) ≤ -1216 := by exact_mod_cast d2
  have hH : (h:ℝ) ≤ 3592 := by rcases band with rfl | rfl | rfl <;> norm_num
  have b0 : binaryPower ((diagonalNumerator p t b (4*h):ℝ)/8) ≤ growth h*(1/2^38) := by
    apply shifted_endpoint band 38
    unfold diagonalNumerator at e0 ⊢
    push_cast at e0 ⊢
    linarith
  have b1 : binaryPower ((positiveNumerator p t b (4*h):ℝ)/32) ≤ growth h*(1/2^38) := by
    apply shifted_endpoint band 38
    unfold positiveNumerator at e1 ⊢
    push_cast at e1 ⊢
    linarith
  have b2 : binaryPower ((negativeNumerator p t b (4*h):ℝ)/32) ≤ growth h*(1/2^38) := by
    apply shifted_endpoint band 38
    unfold negativeNumerator at e2 ⊢
    push_cast at e2 ⊢
    linarith
  have alpha : sqrt (4/15:ℝ) ≤ 13/25 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  have beta : sqrt (4/3:ℝ) ≤ 7/6 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  have diag : diagonalPart p t b (4*h) ≤ value (if h=3589 then 302 else if h=3590 then 196 else 131) := by
    unfold diagonalPart
    exact (mul_le_mul_of_nonneg_left b0 (by norm_num)).trans (by rcases band with rfl | rfl | rfl <;> norm_num [growth,value,unit])
  have positive : positivePart p t b (4*h) (4/15) ≤ value (if h=3589 then 599 else if h=3590 then 389 else 260) := by
    unfold positivePart
    exact (mul_le_mul (mul_le_mul_of_nonneg_left alpha (by norm_num)) b1 (binaryPower_pos _).le
      (by positivity)).trans (by rcases band with rfl | rfl | rfl <;> norm_num [growth,value,unit])
  have negative : negativePart p t b (4*h) (4/3) ≤ value (if h=3589 then 3620 else if h=3590 then 2348 else 1566) := by
    unfold negativePart
    exact (mul_le_mul (mul_le_mul_of_nonneg_left beta (by norm_num)) b2 (binaryPower_pos _).le
      (by positivity)).trans (by rcases band with rfl | rfl | rfl <;> norm_num [growth,value,unit])
  have length : lengthFactor p b ≤ 3/2 := by
    unfold lengthFactor
    apply (Real.sqrt_le_left (by norm_num)).mpr
    have le : binaryPower ((b:ℝ)-p) ≤ binaryPower 0 :=
      binary_le _ _ (sub_nonpos.mpr (Nat.cast_le.mpr bp))
    rw [show binaryPower 0 = 1 from Real.rpow_zero _] at le
    linarith
  have geom : sqrt (diagonalPart p t b (4*h)^2 + positivePart p t b (4*h) (4/15)^2 +
        negativePart p t b (4*h) (4/3)^2) ≤ value (if h=3589 then 3700 else if h=3590 then 2400 else 1600) := by
    apply (Real.sqrt_le_left (value_nonneg _)).mpr
    exact (add_le_add (add_le_add (pow_le_pow_left₀ (by unfold diagonalPart binaryPower; positivity) diag 2)
      (pow_le_pow_left₀ (by unfold positivePart binaryPower; positivity) positive 2))
      (pow_le_pow_left₀ (by unfold negativePart binaryPower; positivity) negative 2)).trans
      (by rcases band with rfl | rfl | rfl <;> norm_num [value,unit])
  exact (mul_le_mul length geom (Real.sqrt_nonneg _) (by norm_num)).trans
    (by rcases band with rfl | rfl | rfl <;> norm_num [d7Cap,value,unit])

private theorem tail_cell {n A i r h : ℕ}
    (band : h=3589 ∨ h=3590 ∨ h=3591) (hn : 1999 ≤ n)
    (hA : A=n^2 ∨ A=n*(n+1)) (score : (2:ℕ)^(4*h) ≤ (n^2+2*n)^4)
    (hi : i ∈ Ico 359 1745) (hr : r ∈ Icc (first i) (last i)) :
    HighMarkedSpatial.cost n A i r ≤ value (tailCap h i)*binaryPower (((r:ℝ)-last i)/2) := by
  let δ := ((r:ℝ)-last i)/2
  obtain ⟨hfirst,hlast⟩ := mem_Icc.mp hr
  have widen (few : cheapMode i) : value (d6Cap h)*binaryPower δ ≤ value (tailCap h i)*binaryPower δ :=
    mul_le_mul_of_nonneg_right
      (by rcases band with rfl | rfl | rfl <;>
        norm_num [d6Cap,tailCap,standardTailCap,few,value,unit]) (binaryPower_pos _).le
  have branches : cheapMode i ∨ (¬cheapMode i ∧ D7 (last i) i (first i)) := by
    by_cases few : cheapMode i
    · exact Or.inl few
    · have mod7 : D7 (last i) i (first i) := by
        rcases (row_data hi).2.2 with p6 | m6 | p7 | m7
        · exact (few (Or.inl p6)).elim
        · exact (few (Or.inr (Or.inl m6))).elim
        · exact (few (Or.inr (Or.inr p7))).elim
        · exact m7
      exact Or.inr ⟨few,mod7⟩
  rcases branches with (prim6 | mod6 | prim7) | ⟨expensive,mod7⟩
  · exact (d6_cell band hn hA score hlast (Or.inl ⟨rfl,rfl,rfl⟩) prim6
      (HighMarkedSpatial.bin i r) (HighMarkedSpatial.mark i) _ _ (HighMarkedSpatial.modulus_box i r) (HighMarkedSpatial.prime_box hi)
      (fun d _ => sieveSign_abs_le d) (fun p _ => HighMarkedFirstRectangle.abs_weight p)).trans (widen (Or.inl prim6))
  · unfold HighMarkedSpatial.cost
    rw [swap n A]
    exact (d6_cell band hn hA score hlast (Or.inr ⟨rfl,rfl,rfl⟩) mod6
      (HighMarkedSpatial.mark i) (HighMarkedSpatial.bin i r) _ _ (HighMarkedSpatial.prime_box hi) (HighMarkedSpatial.modulus_box i r)
      (fun p _ => HighMarkedFirstRectangle.abs_weight p) (fun d _ => sieveSign_abs_le d)).trans (widen (Or.inr (Or.inl mod6)))
  · have few : cheapMode i := Or.inr (Or.inr prim7)
    have widen7 : value (d7Cap h)*binaryPower δ ≤ value (tailCap h i)*binaryPower δ :=
      mul_le_mul_of_nonneg_right (by rcases band with rfl | rfl | rfl <;>
        norm_num [d7Cap,tailCap,standardTailCap,few,value,unit]) (binaryPower_pos _).le
    let b := shift i (last i)
    have cell : HighMarkedSpatial.cost n A i r ≤ BrunLedger.price true i r b (4*h) (4/15) (4/3) :=
      d7_cell hn hA score prim7.1 (HighMarkedSpatial.bin i r) (HighMarkedSpatial.mark i) _ _ (HighMarkedSpatial.modulus_box i r) (HighMarkedSpatial.prime_box hi)
        (fun d _ => sieveSign_abs_le d) (fun p _ => HighMarkedFirstRectangle.abs_weight p)
    have endPt : BrunLedger.price true i (last i) b (4*h) (4/15) (4/3) ≤ value (d7Cap h) :=
      d7_endpoint band prim7
    have decay := BrunLedger.price_decay true (i := i) (b := b) (a := (4*h)) hlast
      (by simp) (4/15) (4/3)
    simp only [ite_true,one_mul] at decay
    refine (cell.trans (decay.trans ?_)).trans widen7
    exact (mul_le_mul_of_nonneg_left endPt (binaryPower_pos δ).le).trans_eq (mul_comm _ _)
  · let b := shift (last i) i
    have admissible : b ≤ r := mod7.2.1.trans hfirst
    have cell : HighMarkedSpatial.cost n A i r ≤ BrunLedger.price false i r b (4*h) (4/15) (4/3) := by
      unfold HighMarkedSpatial.cost
      rw [swap n A]
      exact d7_cell hn hA score admissible (HighMarkedSpatial.mark i) (HighMarkedSpatial.bin i r) _ _ (HighMarkedSpatial.prime_box hi) (HighMarkedSpatial.modulus_box i r)
        (fun p _ => HighMarkedFirstRectangle.abs_weight p) (fun d _ => sieveSign_abs_le d)
    have endPt : BrunLedger.price false i (last i) b (4*h) (4/15) (4/3) ≤ value (d7Cap h) :=
      d7_endpoint band mod7
    have decay := BrunLedger.price_decay false (i := i) (b := b) (a := (4*h)) hlast
      (fun _ => admissible) (4/15) (4/3)
    change BrunLedger.price false i r b (4*h) (4/15) (4/3) ≤
      (3/2:ℝ)*binaryPower δ*BrunLedger.price false i (last i) b (4*h) (4/15) (4/3) at decay
    refine cell.trans (decay.trans ?_)
    refine (mul_le_mul_of_nonneg_left endPt (by unfold binaryPower; positivity)).trans_eq ?_
    rcases band with rfl | rfl | rfl <;>
      norm_num [d7Cap,tailCap,standardTailCap,expensive,value] <;> ring

private theorem normalized {n A i h : ℕ}
    (band : h=3589 ∨ h=3590 ∨ h=3591) (hn : 1999 ≤ n)
    (hA : A=n^2 ∨ A=n*(n+1)) (score : (2:ℕ)^(4*h) ≤ (n^2+2*n)^4)
    (hi : i ∈ Ico 359 1745) :
    |halfTentRectangle n A (HighMarkedSpatial.moduli i) (HighMarkedSpatial.mark i) sieveSign (weight 7062)| /
      sqrt ((n:ℝ)^2+2*n) ≤ value (normalizedCap h i) := by
  let S := sqrt ((n:ℝ)^2+2*n)
  have part := BrunLedger.modulus_partition n A (HighMarkedSpatial.moduli i) (HighMarkedSpatial.mark i)
    (Icc 0 (last i)) sieveSign (weight 7062) (HighMarkedSpatial.covered hi)
  change (∑ r ∈ Icc 0 (last i), halfTentRectangle n A (HighMarkedSpatial.bin i r) (HighMarkedSpatial.mark i) sieveSign (weight 7062)) = _ at part
  have firstPos : 0 < first i := by
    unfold first
    have := (mem_Ico.mp hi).2
    omega
  have prefixEq : Ico 0 (first i) = Ico 0 (first i-1) ∪ {first i-1} := by
    ext r
    simp only [mem_union,mem_Ico,Nat.zero_le,true_and,mem_singleton]
    omega
  have prefixDisj : Disjoint (Ico 0 (first i-1)) {first i-1} := by simp
  have hpref : ∑ r ∈ Ico 0 (first i), HighMarkedSpatial.cost n A i r ≤
      ((first i:ℝ)+prefixExtra h)*value 1 := by
    have before (r : ℕ) (hr : r < first i-1) : HighMarkedSpatial.cost n A i r ≤ value 1 := by
      have early : 43+2*(r+i)+2 ≤ h := by
        unfold first at hr
        rcases band with rfl | rfl | rfl <;> omega
      exact BrunLedger.early_modulus_cell hn early score
        (HighMarkedSpatial.bin i r) (HighMarkedSpatial.mark i) _ _ (HighMarkedSpatial.modulus_box i r)
        (HighMarkedSpatial.prime_box hi) (fun d _ => sieveSign_abs_le d)
        (fun p _ => HighMarkedFirstRectangle.abs_weight p)
    have endBit : HighMarkedSpatial.cost n A i (first i-1) ≤ value (1+prefixExtra h) := by
      have early : 43+2*(first i-1+i)+2 ≤ h+(3591-h) := by
        unfold first at firstPos ⊢
        rcases band with rfl | rfl | rfl <;> omega
      have eq : 2^(3591-h) = 1+prefixExtra h := by rcases band with rfl | rfl | rfl <;> decide
      rw [← eq]
      exact BrunLedger.early_modulus_cell_of_power hn early score
        (HighMarkedSpatial.bin i (first i-1)) (HighMarkedSpatial.mark i) _ _
        (HighMarkedSpatial.modulus_box i _) (HighMarkedSpatial.prime_box hi)
        (fun d _ => sieveSign_abs_le d) (fun p _ => HighMarkedFirstRectangle.abs_weight p)
    rw [prefixEq,Finset.sum_union prefixDisj,Finset.sum_singleton]
    calc
      _ ≤ (∑ _r ∈ Ico 0 (first i-1), value 1) + value (1+prefixExtra h) :=
        add_le_add (sum_le_sum fun r hr => before r (mem_Ico.mp hr).2) endBit
      _ = _ := by
        simp [value]
        rw [Nat.cast_sub (by omega : 1≤first i)]
        ring
  have htail : ∑ r ∈ Icc (first i) (last i), HighMarkedSpatial.cost n A i r ≤ value (summedTail h i) := by
    calc
      _ ≤ value (tailCap h i)*(∑ r ∈ Icc (first i) (last i), binaryPower (((r:ℝ)-last i)/2)) := by
        rw [mul_sum]
        exact sum_le_sum (fun r hr => tail_cell band hn hA score hi hr)
      _ ≤ _ := by
        rcases band with rfl | rfl | rfl
        · have tight := mul_le_mul_of_nonneg_left
            (BrunLedger.geometric_modulus_sum_tight (row_data hi).2.1) (value_nonneg (tailCap 3589 i))
          apply tight.trans
          by_cases few : cheapMode i <;> norm_num [tailCap,summedTail,few,value,unit]
        · have loose := mul_le_mul_of_nonneg_left
            (BrunLedger.geometric_modulus_sum (row_data hi).2.1) (value_nonneg (tailCap 3590 i))
          exact loose.trans (by norm_num [tailCap,summedTail,standardTailCap,value,unit])
        · have loose := mul_le_mul_of_nonneg_left
            (BrunLedger.geometric_modulus_sum (row_data hi).2.1) (value_nonneg (tailCap 3591 i))
          exact loose.trans (by norm_num [tailCap,summedTail,standardTailCap,value,unit])
  have all : Icc 0 (last i) = Ico 0 (last i+1) := by
    ext r
    simp only [mem_Icc,mem_Ico]
    omega
  have tail : Icc (first i) (last i) = Ico (first i) (last i+1) := by
    ext r
    simp only [mem_Icc,mem_Ico]
    omega
  have count : (first i:ℝ) ≤ 1416 := by exact_mod_cast first_cap hi
  rw [←part]
  calc
    _ ≤ (∑ r ∈ Icc 0 (last i), |halfTentRectangle n A (HighMarkedSpatial.bin i r) (HighMarkedSpatial.mark i) sieveSign (weight 7062)|)/S :=
      div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (sqrt_nonneg _)
    _ = ∑ r ∈ Icc 0 (last i), HighMarkedSpatial.cost n A i r := by rw [Finset.sum_div]; rfl
    _ = (∑ r ∈ Ico 0 (first i), HighMarkedSpatial.cost n A i r) + ∑ r ∈ Icc (first i) (last i), HighMarkedSpatial.cost n A i r := by
      rw [all,tail]
      exact (Finset.sum_Ico_consecutive _ (Nat.zero_le _) (by have := (row_data hi).2.1; omega)).symm
    _ ≤ ((first i:ℝ)+prefixExtra h)*value 1+value (summedTail h i) := add_le_add hpref htail
    _ ≤ value (normalizedCap h i) := by
      have count' : (first i:ℝ)+prefixExtra h ≤ 1416+prefixExtra h := by
        linarith only [count]
      have prefixBound := mul_le_mul_of_nonneg_right count' (value_nonneg 1)
      refine (add_le_add prefixBound (le_refl (value (summedTail h i)))).trans_eq ?_
      simp only [normalizedCap,value,Nat.cast_add,Nat.cast_ofNat]
      ring

/-- All actual prime blocks of the high pilot satisfy the same error word. -/
private theorem spatial_at (theta : Theta4) {n A i h : ℕ}
    (band : h=3589 ∨ h=3590 ∨ h=3591) (hn : 1999 ≤ n)
    (hA : A=n^2 ∨ A=n*(n+1)) (score : (2:ℕ)^(4*h) ≤ (n^2+2*n)^4)
    (hi : i ∈ Ico 359 1745) :
    |halfTentRectangle n A (upperModuli 1436 (HighMarkedHarmonic.level i))
        (FinePrimeMass.block (16*i) (16*(i+1))) sieveSign (weight 7062)|
      ≤ value (blockWord h i)*halfTableVolume n 1436 := by
  let S := sqrt ((n:ℝ)^2+2*n)
  have sp : 0<S := by
    apply Real.sqrt_pos.mpr
    have : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    positivity
  have vp : 0 ≤ halfTableVolume n 1436 := by
    unfold halfTableVolume
    exact mul_nonneg (Nat.cast_nonneg _) (LegendreP2.BlockSieve.V_pos
      (fun _ h => (HalfTable.mem_quarterPrefix.mp h).1)).le
  have same : Volume.sievePrimes (boundary 1436) = quarterPrefix 1436 := by
    ext p
    exact Volume.mem_sievePrimes.trans HalfTable.mem_quarterPrefix.symm
  have norm0 := ExplicitPrimeEstimates.half_normalization theta hn (by decide : 88≤1436)
  change sqrt ((n^2+2*n:ℕ):ℝ) ≤ (31:ℝ)/50*1436*((halfRadius n:ℝ)*
    LegendreP2.BlockSieve.V (Volume.sievePrimes (boundary 1436))) at norm0
  rw [same] at norm0
  push_cast at norm0
  change S ≤ (31:ℝ)/50*1436*halfTableVolume n 1436 at norm0
  change |halfTentRectangle n A (HighMarkedSpatial.moduli i) (HighMarkedSpatial.mark i) sieveSign (weight 7062)| ≤ _
  calc
    _ ≤ value (normalizedCap h i)*S := (div_le_iff₀ sp).mp (normalized band (n:=n) (A:=A) (i:=i) hn hA score hi)
    _ ≤ value (normalizedCap h i)*((31:ℝ)/50*1436*halfTableVolume n 1436) :=
      mul_le_mul_of_nonneg_left norm0 (value_nonneg _)
    _ ≤ _ := by
      rw [←mul_assoc]
      apply mul_le_mul_of_nonneg_right _ vp
      rcases band with rfl | rfl | rfl
      · by_cases few : cheapMode i <;>
          norm_num [normalizedCap,prefixExtra,summedTail,blockWord,few,value,unit]
      · norm_num [normalizedCap,prefixExtra,summedTail,standardTailCap,blockWord,value,unit]
      · norm_num [normalizedCap,prefixExtra,summedTail,standardTailCap,blockWord,value,unit]

/-- Sum the spatial charge together with the separately checked harmonic words. -/
theorem analytic_marks_at (theta : Theta4) (root : ExplicitPrimeEstimates.ThetaRoot)
    {n A h : ℕ} (band : h=3589 ∨ h=3590 ∨ h=3591) (hn : 1999 ≤ n) (hA : A=n^2 ∨ A=n*(n+1))
    (score : (2:ℕ)^(4*h) ≤ (n^2+2*n)^4) :
    (unit:ℝ)*DyadicBandNoPairs.markMass n A 1436 6980 ≤
      (((∑ i ∈ Ico 359 1745, blockWord h i)+∑ i ∈ Ico 359 1745, HighMarkedHarmonic.mainWord i:ℕ):ℝ)*
        7062*halfTableVolume n 1436 := by
  have estimate := HighMarkedHarmonic.analytic_marks_of_spatial theta root (n:=n) (A:=A) (blockWord h)
    (fun _ hi => spatial_at theta band hn hA score hi)
  have eq : (∑ i ∈ Ico 359 1745, (HighMarkedHarmonic.mainWord i+blockWord h i)) =
      (∑ i ∈ Ico 359 1745, blockWord h i) + ∑ i ∈ Ico 359 1745, HighMarkedHarmonic.mainWord i := by
    rw [sum_add_distrib,Nat.add_comm]
  exact estimate.trans_eq (congrArg (fun k : ℕ => (k:ℝ)*7062*halfTableVolume n 1436) eq)

private theorem block_sum {h : ℕ} (regular : h=3590 ∨ h=3591) :
    (∑ i ∈ Ico 359 1745, blockWord h i) = if h=3590 then 28402599456 else 19531589616 := by
  rcases regular with rfl | rfl <;> simp [blockWord,Nat.card_Ico]

private def chargedLevel (ji : ℕ × ℕ) : ℕ :=
  if cheapWith ji.2 ji.1 then 21518145 else 27205509

private theorem deep_list_checked :
    ((HighMarkedHarmonic.choices.toList.zipIdx 359).map chargedLevel).sum = 31735103274 := by
  decide +kernel

private theorem deep_block_sum :
    (∑ i ∈ Ico 359 1745, blockWord 3589 i) = 31735103274 := by
  have cols : HighMarkedHarmonic.choices.size = 1386 := by decide +kernel
  have map_eq : (List.range' 359 1386).map (blockWord 3589) =
      (HighMarkedHarmonic.choices.toList.zipIdx 359).map chargedLevel := by
    apply List.ext_getElem
    · simp [cols]
    · intro k left right
      have hk : k < 1386 := by simpa using left
      have hk' : k < HighMarkedHarmonic.choices.size := by simpa only [cols] using hk
      simp only [List.getElem_map,List.getElem_range',List.getElem_zipIdx,
        Array.getElem_toList,one_mul]
      have pos : (359+k)-359 = k := by omega
      simp only [blockWord,eq_self,ite_true,cheapMode,HighMarkedHarmonic.level,
        pos,Array.getElem?_eq_getElem hk',Option.getD_some,chargedLevel]
  rw [show Ico (359:ℕ) 1745 = (List.range' 359 1386).toFinset by
    simp [List.toFinset_range'_1], List.sum_toFinset _ List.nodup_range',map_eq]
  exact deep_list_checked

theorem spatial (theta : Theta4) {n A i : ℕ} (hn : 1999 ≤ n)
    (hA : A=n^2 ∨ A=n*(n+1)) (score : (2:ℕ)^14364 ≤ (n^2+2*n)^4)
    (hi : i ∈ Ico 359 1745) :
    |halfTentRectangle n A (upperModuli 1436 (HighMarkedHarmonic.level i))
        (FinePrimeMass.block (16*i) (16*(i+1))) sieveSign (weight 7062)| ≤
      value 14092056*halfTableVolume n 1436 :=
  spatial_at theta (Or.inr (Or.inr rfl)) hn hA score hi

theorem exact_spatial_sum : (∑ _i ∈ Ico 359 1745, (14092056:ℕ)) = 19531589616 := by
  simp [Nat.card_Ico]

theorem analytic_marks (theta : Theta4) (root : ExplicitPrimeEstimates.ThetaRoot)
    {n A : ℕ} (hn : 1999 ≤ n) (hA : A=n^2 ∨ A=n*(n+1))
    (score : (2:ℕ)^14364 ≤ (n^2+2*n)^4) :
    (unit:ℝ)*DyadicBandNoPairs.markMass n A 1436 6980 ≤
      ((19531589616+∑ i ∈ Ico 359 1745, HighMarkedHarmonic.mainWord i:ℕ):ℝ)*
        7062*halfTableVolume n 1436 := by
  refine (analytic_marks_at (h:=3591) theta root (Or.inr (Or.inr rfl)) hn hA score).trans_eq ?_
  exact congrArg (fun c : ℕ => ((c+∑ i ∈ Ico 359 1745, HighMarkedHarmonic.mainWord i:ℕ):ℝ)*
    7062*halfTableVolume n 1436) (block_sum (Or.inr rfl))

theorem analytic_marks_3590 (theta : Theta4) (root : ExplicitPrimeEstimates.ThetaRoot)
    {n A : ℕ} (hn : 1999 ≤ n) (hA : A=n^2 ∨ A=n*(n+1))
    (score : (2:ℕ)^14360 ≤ (n^2+2*n)^4) :
    (unit:ℝ)*DyadicBandNoPairs.markMass n A 1436 6980 ≤
      ((28402599456+∑ i ∈ Ico 359 1745, HighMarkedHarmonic.mainWord i:ℕ):ℝ)*
        7062*halfTableVolume n 1436 := by
  refine (analytic_marks_at (h:=3590) theta root (Or.inr (Or.inl rfl)) hn hA score).trans_eq ?_
  exact congrArg (fun c : ℕ => ((c+∑ i ∈ Ico 359 1745, HighMarkedHarmonic.mainWord i:ℕ):ℝ)*
    7062*halfTableVolume n 1436) (block_sum (Or.inl rfl))

theorem analytic_marks_3589 (theta : Theta4) (root : ExplicitPrimeEstimates.ThetaRoot)
    {n A : ℕ} (hn : 1999 ≤ n) (hA : A=n^2 ∨ A=n*(n+1))
    (score : (2:ℕ)^14356 ≤ (n^2+2*n)^4) :
    (unit:ℝ)*DyadicBandNoPairs.markMass n A 1436 6980 ≤
      ((31735103274+∑ i ∈ Ico 359 1745, HighMarkedHarmonic.mainWord i:ℕ):ℝ)*
        7062*halfTableVolume n 1436 := by
  refine (analytic_marks_at (h:=3589) theta root (Or.inl rfl) hn hA score).trans_eq ?_
  exact congrArg (fun c : ℕ => ((c+∑ i ∈ Ico 359 1745, HighMarkedHarmonic.mainWord i:ℕ):ℝ)*
    7062*halfTableVolume n 1436) deep_block_sum

/-- With the checked harmonic sum, both physical readouts, and zero
pair refund, the lower high-pilot band has this exact margin. -/
theorem exact_margin : DyadicBandNoPairs.marginWord 14368 8457611241541 = 4425316894 := by
  norm_num [DyadicBandNoPairs.marginWord,DyadicBandNoPairs.initial,HalfTable.scale]

end
end OppermannP2.HighMarkedSpatial3591
