import OppermannP2.Analytic.D8GroupedSpatial
import OppermannP2.Analytic.D8GroupedRefund
import OppermannP2.Analytic.D8RightMoments
import OppermannP2.Analytic.D8SameBitMass
import OppermannP2.Analytic.D8SignedBox

/-! The low D8 same-bit event at the same physical normalization as
the grouped distinct-bit refund. -/

namespace OppermannP2.D8SameBitBudget

open Finset Real LegendreP2
open HalfTable (halfTableVolume quarterPrefix scale)
open DyadicPrimeMass (boundary Theta4)
open AdaptiveLaneDensity (bin)
open D8GroupedSpatial (boxPrice)
open BlockSieve (V)
open private fullBoxError from OppermannP2.Analytic.D8SameBitRectangle
open private event charge bitPrimes from OppermannP2.Analytic.D8MixedRefund
open scoped Classical

noncomputable section

set_option Elab.async false
set_option maxHeartbeats 900000

private theorem full_bit (p : ℕ) (hp : 48 ≤ p) : bitPrimes p = FinePrimeMass.block (16*p) (16*p+16) := by
  have lo : FinePrimeMass.boundary (16*p) = (2:ℝ)^p := by
    unfold FinePrimeMass.boundary
    rw [show ((16*p:ℕ):ℝ)/16 = (p:ℝ) by push_cast; ring,rpow_natCast]
  have hi : FinePrimeMass.boundary (16*p+16) = (2:ℝ)^(p+1:ℕ) := by
    rw [show 16*p+16=16*(p+1) by omega]
    unfold FinePrimeMass.boundary
    rw [show ((16*(p+1):ℕ):ℝ)/16 = ((p+1:ℕ):ℝ) by push_cast; ring,rpow_natCast]
  ext q
  unfold bitPrimes
  rw [mem_filter,mem_Ico,FinePrimeMass.mem_block (by omega) (by omega),lo,hi]
  have lowEq : (2:ℝ)^p = ((2^p:ℕ):ℝ) := by push_cast; rfl
  have hiEq : (2:ℝ)^(p+1:ℕ) = ((2*2^p:ℕ):ℝ) := by push_cast; rw [pow_succ,mul_comm]
  rw [lowEq,hiEq]
  norm_cast
  exact ⟨fun ⟨⟨l,h⟩,prime⟩ => ⟨prime,l,h⟩, fun ⟨prime,l,h⟩ => ⟨⟨l,h⟩,prime⟩⟩

def lowerMass (p : ℕ) : ℝ := (AdaptiveD9IntegratedReciprocal.mass (16*p) (16*p+16):ℝ)/scale

def upperMass (p : ℕ) : ℝ := (D8RightMoments.upperWord p:ℝ)/scale

/-- The normalized credit from one complete prime bit. -/
def diagonalPrice (Z a J Y p T : ℕ) (e : ℝ) (eta : ℕ → ℝ) : ℝ :=
  (J-Y-8*(p+1):ℕ) *
    ((lowerMass p ^2 * D8SignedBox.volumeRatio Z (4*p)*(1-e) -
      boxPrice Z a p p T eta - 1/(2:ℝ)^43)/2 -
      (19:ℝ)/15*((Z:ℝ)/(4*p))*upperMass p^3)

theorem diagonal_sound (theta : Theta4) (vol_ratio : FineD9.QuarterVolumeRatio)
    {n A a Z J Y p level : ℕ} (hn : 40001 ≤ n) (hA : A=n^2 ∨ A=n*(n+1))
    (height : 2^a ≤ (n^2+2*n)^4) (room : 32*p+96 ≤ a)
    (zlo : 192 ≤ Z) (cut : Z ≤ 4*p) (lo : 48 ≤ p) (hi : p ≤ 63)
    (gap : Y+8*(p+1) ≤ J) (big : 15 ≤ level/4) (multiple : level%8=0)
    {rows : Bool → ℕ → Finset (Finset ℕ)} (B : AdaptiveSupport.Brackets (quarterPrefix (4*p)) rows)
    {e : ℝ} (loss : e ≤ 1) (relative : V (quarterPrefix (4*p))*(1-e) ≤ AdaptiveSupport.harmonic (rows false level))
    (eta : ℕ → ℝ) (counts : ∀ k ∈ Icc 1 15,
      ((bin (rows false level) (level/4-k)).card:ℝ) ≤ eta k*(2:ℝ)^(level/4-k:ℕ)) :
    diagonalPrice Z a J Y p (p+level/4) e eta * halfTableVolume n Z ≤
    ∑ m ∈ SieveMass.halfInterval n A, if event p m then halfTent n A m*charge J Y p else 0 := by
  let X := AdaptivePairD6Prices.height n
  let M := halfTableVolume n Z
  let S := boxPrice Z a p p (p+level/4) eta
  let Q := bitPrimes p
  let cost := |fullBoxError n A Q (AdaptiveWindow.moduli (rows false level))|
  have hn' : 1999 ≤ n := by omega
  have xp : 0 < X := by
    have npos : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
    unfold X AdaptivePairD6Prices.height
    positivity
  have b₀ : Q ⊆ (Ico (2^p) (2*2^p)).filter Nat.Prime := Subset.rfl
  have raw := D8SameBitTriples.same_bit_spatial theta hn' hA height (by omega : 47 ≤ p) big
    (by omega : level ≤ 4*(level/4)) B b₀ eta counts
  have normal := raw.trans (D8GroupedSpatial.normalizedPrice_le_enlarged a p p (level/4) (p+level/4) big rfl eta)
  have norm : X ≤ (62*(Z:ℝ)/100)*M := by
    have base := ExplicitPrimeEstimates.half_normalization (n:=n) (Z:=Z) theta hn' (by omega)
    change sqrt (((n^2+2*n:ℕ):ℝ)) ≤ (31:ℝ)/50*Z*halfTableVolume n Z at base
    rw [show (31:ℝ)/50*Z = 62*(Z:ℝ)/100 by ring] at base
    simpa only [X,M,AdaptivePairD6Prices.height,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using base
  have spatial : cost ≤ S*M := by
    have en := (div_nonneg (abs_nonneg _) xp.le).trans normal
    have transport := (div_le_iff₀ xp).mp normal
    have scaled := mul_le_mul_of_nonneg_left norm en
    exact transport.trans (scaled.trans_eq (by unfold S boxPrice; ring))
  have qGeom : Q = FinePrimeMass.block (16*p) (16*p+16) := full_bit p lo
  have ln : 0 ≤ lowerMass p := by unfold lowerMass; positivity
  have lower : lowerMass p ≤ ∑ q ∈ Q,(q:ℝ)⁻¹ := by
    rw [qGeom]
    exact AdaptiveD9IntegratedReciprocal.mass_sound (by omega) (by omega)
  have massUpper := D8RightMoments.upperWord_sound lo
  have upper : (∑ q ∈ Q,(q:ℝ)⁻¹) ≤ upperMass p := by simpa only [qGeom,upperMass] using massUpper.2
  have d8 := D8SameBitTriples.same_bit_event_lower theta hn height room zlo cut lo hi b₀ ln lower upper
    massUpper.1 loss B relative spatial
  have volume := FineD9.relVolume_of_ratio vol_ratio (n:=n) (by omega : 160 ≤ Z) cut
  have harmonic : lowerMass p^2 * D8SignedBox.volumeRatio Z (4*p)*(1-e)*M ≤
      (halfRadius n:ℝ)*lowerMass p^2*V (quarterPrefix (4*p))*(1-e) := by
    have le := mul_le_mul_of_nonneg_left volume (mul_nonneg (sq_nonneg (lowerMass p)) (sub_nonneg.mpr loss))
    unfold D8SignedBox.volumeRatio M halfTableVolume
    unfold halfTableVolume at le
    linarith only [le]
  have event_eq : ∀ m, event p m = (SieveMass.Rough (boundary (4*p)) m ∧ 2 ≤ (Q.filter (· ∣ m)).card) := by
    intro m
    unfold event
    have bp : boundary (4*p) = ((2:ℕ)^p:ℕ) := by
      unfold boundary
      rw [show ((4*p:ℕ):ℝ)/4 = (p:ℝ) by push_cast; ring,rpow_natCast]
      push_cast
      rfl
    rw [bp]
  have gain : charge J Y p = ((J-Y-8*(p+1):ℕ):ℝ) := by
    have gR : ((Y+8*(p+1):ℕ):ℝ) ≤ (J:ℝ) := by exact_mod_cast gap
    push_cast at gR
    unfold charge
    rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
    push_cast
    rw [max_eq_right]
    linarith only [gR]
  have debit : ((lowerMass p^2 * D8SignedBox.volumeRatio Z (4*p)*(1-e) -
      S-1/(2:ℝ)^43)/2-(19:ℝ)/15*((Z:ℝ)/(4*p))*upperMass p^3)*M ≤
      ∑ m ∈ SieveMass.halfInterval n A, if event p m then halfTent n A m else 0 := by
    simp_rw [event_eq]
    linarith only [harmonic,d8]
  unfold diagonalPrice
  rw [mul_assoc,←gain]
  refine (mul_le_mul_of_nonneg_left debit (by rw [gain]; positivity)).trans_eq ?_
  rw [mul_sum]
  apply sum_congr rfl
  intro m _
  split_ifs <;> ring

#print axioms diagonal_sound

end
end OppermannP2.D8SameBitBudget
