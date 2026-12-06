import OppermannP2.Analytic.D8SameBitMultiplicity
import OppermannP2.Analytic.D8TripleSieveUpper
import OppermannP2.Analytic.D8SameBitRectangle

/-! Symmetry and the square debit for the same-bit box. -/

namespace OppermannP2.D8SameBitTriples

open Finset Real LegendreP2
open HalfTable (halfTableVolume quarterPrefix)
open LegendreP2.DyadicPrimeMass (Theta4 boundary)
open BlockSieve (V V_pos)
open scoped Classical
open private scale_room from OppermannP2.Analytic.D8TripleSieveUpper
open private hits from OppermannP2.Analytic.D8SameBitMultiplicity
open private fullBoxError from OppermannP2.Analytic.D8SameBitRectangle

noncomputable section

set_option Elab.async false
set_option maxHeartbeats 220000

private theorem pairSubsets_insert {B : Finset ℕ} {p : ℕ} (new : p∉B) (f : ℕ→ℝ) :
    (∑ S∈(insert p B).powersetCard 2, f (BlockSieve.divisor S)) =
      (∑ S∈B.powersetCard 2, f (BlockSieve.divisor S)) + ∑ q∈B, f (p*q) := by
  have absent {S : Finset ℕ} (h : S∈B.powersetCard 1) : p∉S :=
    fun hq => new ((mem_powersetCard.mp h).1 hq)
  have sep : Disjoint (B.powersetCard (1+1)) ((B.powersetCard 1).image (insert p)) := by
    apply disjoint_left.mpr
    intro S hs im
    obtain ⟨R,_,rfl⟩ := mem_image.mp im
    exact new ((mem_powersetCard.mp hs).1 (mem_insert_self ..))
  have inj : Set.InjOn (insert p) (B.powersetCard 1 : Set (Finset ℕ)) := by
    intro S hs T ht eq
    simpa only [erase_insert (absent hs),erase_insert (absent ht)] using
      congrArg (fun U : Finset ℕ => U.erase p) eq
  rw [show (2:ℕ)=1+1 by decide,powersetCard_succ_insert new,sum_union sep,sum_image inj]
  congr 1
  calc
    _ = ∑ S∈B.powersetCard 1, f (p*BlockSieve.divisor S) := by
      apply sum_congr rfl
      intro S hs
      rw [BlockSieve.divisor,prod_insert (absent hs)]
      rfl
    _ = _ := by rw [powersetCard_one,sum_map]; simp [BlockSieve.divisor]

private theorem fullBox_pairs_and_squares (B : Finset ℕ) (f : ℕ→ℝ) :
    (∑ p∈B, ∑ q∈B, f (p*q)) =
      2*(∑ S∈B.powersetCard 2, f (BlockSieve.divisor S)) + ∑ q∈B, f (q*q) := by
  induction B using Finset.induction_on with
  | empty => simp [powersetCard_eq_empty.mpr (by simp : (∅ : Finset ℕ).card < 2)]
  | @insert p B new ih =>
    rw [pairSubsets_insert new, sum_insert new]
    simp_rw [sum_insert new,sum_add_distrib]
    have commute : (∑ q∈B, f (q*p)) = ∑ q∈B, f (p*q) := by
      exact sum_congr rfl (fun q _ => by rw [Nat.mul_comm q p])
    rw [commute,ih]
    ring

/-- Subtract the diagonal of the ordered square and the triple correction,
then count each qualifying point once. -/
theorem same_bit_event_from_square {B : Finset ℕ} {z : ℝ}
    (prime : ∀ q∈B, Nat.Prime q) (cutoff : ∀ q∈B, z ≤ q) (n A : ℕ) :
    ((∑ p∈B, ∑ q∈B, SieveMass.cofactorMass n A (p*q) z) -
      (∑ q∈B, SieveMass.cofactorMass n A (q*q) z))/2 -
      2*(∑ d∈tripleProducts B, SieveMass.cofactorMass n A d z) ≤
      ∑ m∈SieveMass.halfInterval n A,
        if SieveMass.Rough z m ∧ 2 ≤ (B.filter (· ∣ m)).card then halfTent n A m else 0 := by
  have relation := fullBox_pairs_and_squares B (fun d => SieveMass.cofactorMass n A d z)
  have lower := same_bit_multiplicity_lower prime cutoff n A
  rw [sum_image (primeProducts_injective prime)] at lower
  simp only [hits] at lower
  rw [relation]
  convert lower using 1 <;> first | rfl | ring

/-- The diagonal square term costs at most one fixed-point unit of volume
for a whole prime bit in the certified height range. -/
theorem same_bit_square_upper (theta : Theta4) {n A a Z p : ℕ} (hn : 40001 ≤ n)
    (height : 2^a ≤ (n^2+2*n)^4) (room : 32*p+96 ≤ a) (pmin : 48 ≤ p)
    (zlo : 192 ≤ Z) (bit : Z ≤ 4*p) {B : Finset ℕ}
    (box : B ⊆ (Ico (2^p) (2*2^p)).filter Nat.Prime) {z : ℝ} :
    ∑ q∈B, SieveMass.cofactorMass n A (q*q) z ≤ halfTableVolume n Z/(2:ℝ)^43 := by
  let W := halfTableVolume n Z
  let P := (2:ℝ)^p
  let rho := (1001:ℝ)/(690*p)
  let r := (halfRadius n:ℝ)
  have pp : 0 < P := by dsimp [P]; positivity
  have rp : 0 ≤ r := by dsimp [r]; positivity
  have vp : 0 < V (quarterPrefix Z) := V_pos (fun _ hp => (HalfTable.mem_quarterPrefix.mp hp).1)
  have wn : 0 ≤ W := mul_nonneg rp vp.le
  have pR : (0:ℝ)<p := by exact_mod_cast (by omega : 0<p)
  have densP : (B.card:ℝ) ≤ rho*P := by
    have sub := (Nat.cast_le.mpr (card_le_card box) : (B.card:ℝ) ≤ _)
    have bound := sub.trans (dyadic_prime_density theta (by omega : 40 ≤ p))
    dsimp [rho,P]
    convert bound using 1
    ring
  have count (q : ℕ) (hq : q∈B) : SieveMass.cofactorMass n A (q*q) z ≤ r/P^2+1 := by
    have boxed := mem_filter.mp (box hq)
    have qpos : 0 < q*q := Nat.mul_pos boxed.2.pos boxed.2.pos
    have lower : P ≤ (q:ℝ) := by dsimp [P]; exact_mod_cast (mem_Ico.mp boxed.1).1
    have subset : SieveMass.cofactorMass n A (q*q) z ≤
        ∑ m∈SieveMass.halfInterval n A, if q*q∣m then halfTent n A m else 0 := by
      unfold SieveMass.cofactorMass
      apply sum_le_sum
      intro m _
      by_cases hm : SieveMass.Survives z (q*q) m
      · rw [ite_eq_left hm,ite_eq_left hm.1]
      · rw [ite_eq_right hm]
        split_ifs <;> first | exact le_max_left _ _ | exact le_rfl
    have err := (halfTent_discrepancy_bound (A:=A) (by omega : 2≤n) qpos).trans (min_le_left _ _)
    change |(∑ m∈SieveMass.halfInterval n A, if q*q∣m then halfTent n A m else 0) - r/((q*q:ℕ):ℝ)| ≤ 1 at err
    have main := div_le_div_of_nonneg_left rp (by positivity : 0 < P^2)
      (show P^2 ≤ ((q*q:ℕ):ℝ) by rw [Nat.cast_mul,←pow_two]; exact pow_le_pow_left₀ pp.le lower 2)
    linarith only [subset,(le_abs_self _).trans err,main]
  have raw : (∑ q∈B, SieveMass.cofactorMass n A (q*q) z) ≤ rho/P*r+rho*P := by
    calc
      _ ≤ ∑ q∈B, (r/P^2+1) := sum_le_sum count
      _ ≤ rho*P*(r/P^2+1) := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right densP (by positivity)
      _ = _ := by field_simp [pp.ne']
  have base : (2:ℝ)^22 ≤ boundary Z := by
    rw [←rpow_natCast]
    exact rpow_le_rpow_of_exponent_le (by norm_num) (by
      have h : (192:ℝ) ≤ Z := by exact_mod_cast zlo
      norm_num
      linarith)
  have volume := AdaptiveD9SharpSpatial.density_set_sharp theta base (quarterPrefix Z)
    (fun q h => ⟨(HalfTable.mem_quarterPrefix.mp h).1,(HalfTable.mem_quarterPrefix.mp h).2.le⟩)
  have logZ : log (boundary Z) = (Z:ℝ)/4*log 2 := by unfold boundary; rw [log_rpow (by norm_num)]
  rw [logZ] at volume
  have bitR : (Z:ℝ) ≤ 4*p := by exact_mod_cast bit
  have coarse : (0.56088:ℝ) ≤ V (quarterPrefix Z)*(p:ℝ)*(0.70:ℝ) := by
    refine volume.le.trans ?_
    have l2 : log (2:ℝ) ≤ 0.70 := by linarith [Real.log_two_lt_d9]
    have rr : (Z:ℝ)/4 ≤ p := by linarith
    exact (by nlinarith only [mul_le_mul rr l2 (by positivity : 0 ≤ log (2:ℝ)) pR.le,
      mul_le_mul_of_nonneg_left (mul_le_mul rr l2 (by positivity : 0 ≤ log (2:ℝ)) pR.le) vp.le])
  have rV : rho ≤ 2*V (quarterPrefix Z) := by
    dsimp [rho]
    apply (div_le_iff₀ (by positivity : (0:ℝ)<690*p)).2
    nlinarith only [coarse]
  have large : (2:ℝ)^48 ≤ P := pow_le_pow_right₀ (by norm_num) pmin
  have harmonic : rho/P*r ≤ W/(2:ℝ)^44 := by
    apply (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right rV pp.le) rp).trans
    unfold W halfTableVolume
    calc
      _ ≤ (2*V (quarterPrefix Z)/(2:ℝ)^48)*r :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) (by norm_num) large) rp
      _ ≤ _ := by
        norm_num
        nlinarith only [mul_nonneg rp vp.le]
  have scaleNorm := (scale_room height room).trans
    (div_le_div_of_nonneg_right (AdaptiveD9SharpSpatial.normalization theta hn (by omega : 88 ≤ Z)) (by norm_num))
  have expo : P*(2:ℝ)^96 ≤ (2:ℝ)^(4*p:ℕ) := by
    dsimp [P]
    rw [←pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have rough : rho*(309/500)*Z ≤ 4 := by
    unfold rho
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity : (0:ℝ)<690*p)).2
    linarith only [bitR]
  have spatial : rho*P ≤ W/(2:ℝ)^44 := by
    have rnon : 0 ≤ rho := by dsimp [rho]; positivity
    have scale := mul_le_mul_of_nonneg_left (expo.trans scaleNorm) rnon
    have short : rho*(P*(2:ℝ)^96) ≤ 4*W/4096 := by
      refine scale.trans ?_
      have h := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right rough wn) (by norm_num : (0:ℝ)≤4096)
      convert h using 1
      ring
    apply (le_div_iff₀ (by positivity : (0:ℝ)<2^44)).2
    refine (mul_le_mul_of_nonneg_left (by norm_num : (2:ℝ)^44 ≤ 2^96) (mul_nonneg rnon pp.le)).trans ?_
    nlinarith only [short,wn]
  exact raw.trans (by nlinarith only [harmonic,spatial] : _ ≤ W/(2:ℝ)^43)

/-- A single analytic rule gives a lower bound for any low-height same-bit
box from one lower sieve row and its D6 support bound. -/
theorem same_bit_event_lower (theta : Theta4) {n A a Z p level : ℕ}
    (hn : 40001 ≤ n) (height : 2^a ≤ (n^2+2*n)^4) (room : 32*p+96 ≤ a)
    (zlo : 192 ≤ Z) (cut : Z ≤ 4*p) (plo : 48 ≤ p) (phi : p ≤ 63)
    {B : Finset ℕ} (box : B ⊆ (Ico (2^p) (2*2^p)).filter Nat.Prime)
    {l u e E : ℝ} (ln : 0 ≤ l) (lower : l ≤ ∑ q∈B, (q:ℝ)⁻¹)
    (upper : ∑ q∈B, (q:ℝ)⁻¹ ≤ u) (massCap : 1/(p:ℝ) ≤ u) (loss : e ≤ 1)
    {rows : Bool → ℕ → Finset (Finset ℕ)}
    (brackets : AdaptiveSupport.Brackets (quarterPrefix (4*p)) rows)
    (relative : V (quarterPrefix (4*p))*(1-e) ≤ AdaptiveSupport.harmonic (rows false level))
    (spatial : |fullBoxError n A B (AdaptiveWindow.moduli (rows false level))| ≤ E) :
    ((halfRadius n:ℝ)*l^2*V (quarterPrefix (4*p))*(1-e)-E-halfTableVolume n Z/(2:ℝ)^43)/2 -
      (19:ℝ)/15*((Z:ℝ)/(4*p))*halfTableVolume n Z*u^3 ≤
      ∑ m∈SieveMass.halfInterval n A,
        if SieveMass.Rough (boundary (4*p)) m ∧ 2 ≤ (B.filter (· ∣ m)).card then halfTent n A m else 0 := by
  have prime q (hq : q∈B) := (mem_filter.mp (box hq)).2
  have above q (hq : q∈B) : boundary (4*p) ≤ (q:ℝ) := by
    unfold boundary
    rw [show ((4*p:ℕ):ℝ)/4 = (p:ℝ) by push_cast; ring,rpow_natCast]
    exact_mod_cast (mem_Ico.mp (mem_filter.mp (box hq)).1).1
  have re : V (Nat.primesBelow ⌈boundary (4*p)⌉₊)*(1-e) ≤ AdaptiveSupport.harmonic (rows false level) := relative
  have sq := same_bit_main_lower (n:=n) (A:=A) (z:=boundary (4*p)) B brackets re
  have square := same_bit_square_upper (A:=A) (z:=boundary (4*p)) theta hn height room plo zlo cut box
  have triple := triple_cofactor_upper (A:=A) theta hn height room zlo plo phi box upper massCap
  have vnon : 0 ≤ V (quarterPrefix (4*p)) := (V_pos (fun _ h => (HalfTable.mem_quarterPrefix.mp h).1)).le
  have mass_lower := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ln lower 2) (Nat.cast_nonneg (halfRadius n))) vnon)
    (sub_nonneg.mpr loss)
  have event_bound := same_bit_event_from_square prime above n A
  change (halfRadius n:ℝ)*(∑ q∈B, (q:ℝ)⁻¹)^2*V (quarterPrefix (4*p))*(1-e) - _ ≤ _ at sq
  linarith only [sq,square,triple,mass_lower,spatial,event_bound]

#print axioms same_bit_event_from_square
#print axioms same_bit_square_upper
#print axioms same_bit_event_lower

end
end OppermannP2.D8SameBitTriples
