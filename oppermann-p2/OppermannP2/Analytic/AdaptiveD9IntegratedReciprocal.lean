import OppermannP2.Analytic.AdaptiveD9VariablePairRefund
import OppermannP2.Analytic.SchoenfeldShortIntegrated
import OppermannP2.Analytic.SchoenfeldSieveInputs
import OppermannP2.Analytic.TailPrimeInputsRH

/-! Directed lower words for the actual sixteenth-bit prime bins. The
integrated reciprocal estimate is already sufficient at the first D9
pair cutoff, and the product ratio retains its existing word. -/

namespace OppermannP2.AdaptiveD9IntegratedReciprocal

open Finset Real LegendreP2
open LegendreP2.DusartReduction
open LegendreP2.DyadicPrimeMass (log_bounds)
open FinePrimeMass (boundary boundary_log)
open HalfTable (scale halfTableVolume quarterPrefix)
open AdaptiveWords (profileValue)
open AdaptiveD9VariablePairMass (harmonicWord)
open private round_div from OppermannP2.Analytic.PrimeMass
open private floor_word from OppermannP2.Analytic.AdaptiveD9VariablePairMass
open private volume_nonneg' from OppermannP2.FineD9Pairs
open private orderedPairs_injective from OppermannP2.Analytic.AdaptiveWindow
open private old_box from OppermannP2.Analytic.AdaptiveD9VariablePairRefund

noncomputable section

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

def errorWord (q : ℕ) : ℕ := Elementary.up (63*q*scale) (16000*2^(q/32))

def lowerWord (q : ℕ) : ℕ := scale/q - Elementary.up scale (2*q^2) - errorWord q

theorem reciprocal_error {q : ℕ} (qlo : 760 ≤ q) :
    |D (boundary (q+1))-D (boundary q)| ≤ (63*(q:ℝ))/(16000*(2:ℝ)^(q/32:ℕ)) := by
  have ap : (0:ℝ) < boundary q := by unfold boundary; positivity
  have before : (2:ℝ)^25 ≤ boundary q := by
    unfold boundary
    rw [←rpow_natCast]
    apply rpow_le_rpow_of_exponent_le (by norm_num)
    have hq : (760:ℝ) ≤ (q:ℝ) := by exact_mod_cast qlo
    push_cast
    linarith
  have grow : boundary q ≤ boundary (q+1) := FineD9.boundary_mono (Nat.le_succ q)
  have hlog : log (boundary (q+1))-log (boundary q) ≤ 1/2 := by
    rw [boundary_log,boundary_log]
    push_cast
    have id : (((q:ℝ)+1)/16)*log 2-((q:ℝ)/16)*log 2=log 2/16 := by ring
    rw [id]
    linarith only [log_two_lt_d9]
  have logA : log (boundary q) ≤ 0.7*q/16 := by
    rw [boundary_log]
    have lower : (0:ℝ) ≤ (q:ℝ)/16 := by positivity
    have log2 : log (2:ℝ) ≤ 0.7 := by linarith only [log_two_lt_d9]
    exact (mul_le_mul_of_nonneg_left log2 lower).trans_eq (by ring)
  have sqrtA : (2:ℝ)^(q/32:ℕ) ≤ sqrt (boundary q) := by
    apply Real.le_sqrt_of_sq_le
    rw [←pow_mul,←rpow_natCast]
    unfold boundary
    apply rpow_le_rpow_of_exponent_le (by norm_num)
    have h : (32*(q/32:ℕ):ℝ) ≤ q := by exact_mod_cast (Nat.mul_div_le q 32)
    push_cast
    linarith
  have analytic := SchoenfeldUpstream.short_reciprocal_integrated TailPrimeInputsRH.rh before grow hlog
  calc
    _ ≤ 0.09*(log (boundary q)/sqrt (boundary q)) := analytic
    _ ≤ 0.09*((0.7*q/16)/((2:ℝ)^(q/32:ℕ))) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact (div_le_div_of_nonneg_right logA (sqrt_nonneg _)).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) sqrtA)
    _ = _ := by ring

theorem lowerWord_sound {q : ℕ} (qlo : 760 ≤ q) :
    (lowerWord q:ℝ)/scale ≤ ∑ p ∈ FinePrimeMass.block q (q+1), (p:ℝ)⁻¹ := by
  let a := boundary q
  let b := boundary (q+1)
  let c : ℝ := 63*(q:ℝ)/(16000*(2:ℝ)^(q/32:ℕ))
  have grow : a ≤ b := FineD9.boundary_mono (Nat.le_succ q)
  have geom := FinePrimeMass.block_geometry (show q < q+1 by omega) (by omega)
    (show 26 ≤ 69*q/1600 by omega)
  have rat : log (log b)-log (log a) = log (1+1/(q:ℝ)) := by
    refine geom.2.2.2.2.trans ?_
    push_cast
    congr 1
    ring
  have q0 : 0 < q := by omega
  have err : -c ≤ D b-D a := (abs_le.mp (reciprocal_error qlo)).1
  unfold D at err
  let S := ∑ p ∈ FinePrimeMass.block q (q+1), (p:ℝ)⁻¹
  have integral : S = Cutpoints.cumulative ⌊b⌋₊ - Cutpoints.cumulative ⌊a⌋₊ := by
    change (∑ p ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime,(p:ℝ)⁻¹) = _
    simpa only [one_div] using PrimeMass.bin_eq (Nat.floor_mono grow)
  have pure := (log_bounds (by positivity : 0 ≤ 1/(q:ℝ))).1
  rw [show (1/(q:ℝ))^2/2 = 1/(2*(q:ℝ)^2) by ring] at pure
  have env : 1/(q:ℝ)-1/(2*(q:ℝ)^2)-c ≤ S := by linarith only [err,rat,integral,pure]
  have sp : (0:ℝ) < scale := by norm_num [scale]
  have roundErr : (scale:ℝ)*c ≤ errorWord q := by
    have out := (round_div (63*q*scale) (16000*2^(q/32)) (by positivity)).2
    unfold c errorWord
    push_cast at out
    convert out using 1
    ring
  have linear := (round_div scale q q0).1
  have quad := (round_div scale (2*q^2) (by positivity)).2
  push_cast at quad
  by_cases pos : Elementary.up scale (2*q^2)+errorWord q ≤ scale/q
  · apply (div_le_iff₀ sp).mpr
    have combine := mul_le_mul_of_nonneg_left env sp.le
    unfold lowerWord
    rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
    have quad' : (scale:ℝ)*(1/(2*(q:ℝ)^2)) ≤ Elementary.up scale (2*q^2) := by
      simpa only [div_eq_mul_inv,one_mul] using quad
    have linear' : ((scale/q:ℕ):ℝ) ≤ (scale:ℝ)*(1/(q:ℝ)) := by
      simpa only [div_eq_mul_inv,one_mul] using linear
    linarith only [combine,quad',linear',roundErr]
  · have zero : lowerWord q = 0 := by unfold lowerWord; omega
    rw [zero,Nat.cast_zero,zero_div]
    exact sum_nonneg (fun _ _ => by positivity)

def mass (lo hi : ℕ) : ℕ := ∑ q ∈ Ico lo hi, lowerWord q

theorem mass_sound {lo hi : ℕ} (loMin : 760 ≤ lo) (ordered : lo ≤ hi) :
    (mass lo hi:ℝ)/scale ≤ ∑ p ∈ FinePrimeMass.block lo hi, (p:ℝ)⁻¹ := by
  rw [FineD9.sum_over_bins lo hi ordered,mass,Nat.cast_sum,sum_div]
  exact sum_le_sum fun q hq => lowerWord_sound (loMin.trans (mem_Ico.mp hq).1)

theorem harmonic_sound {n Z v m l : ℕ}
    (zlo : 190 ≤ Z) (hv : Z ≤ v) {P Q : Finset ℕ}
    (ordered : ∀ r ∈ P ×ˢ Q, r.1.Prime ∧ r.2.Prime ∧ r.1 < r.2)
    (left : (m:ℝ)/scale ≤ ∑ p ∈ P, (p:ℝ)⁻¹)
    (right : (l:ℝ)/scale ≤ ∑ q ∈ Q, (q:ℝ)⁻¹) :
    profileValue (harmonicWord Z v m l)*halfTableVolume n Z ≤
      (halfRadius n:ℝ)*(∑ d ∈ (P ×ˢ Q).image (fun r => (r.1*r.2:ℕ)), (d:ℝ)⁻¹)*
        LegendreP2.BlockSieve.V (quarterPrefix v) := by
  let C := ((m:ℝ)/scale)*((l:ℝ)/scale)
  let ratio := (Z:ℝ)/v*(27^4/(27^4+11))
  let R := ∑ d ∈ (P ×ˢ Q).image (fun r => (r.1*r.2:ℕ)), (d:ℝ)⁻¹
  have compare : C ≤ R := by
    unfold C R
    rw [sum_image (orderedPairs_injective ordered)]
    have flip (r : ℕ×ℕ) : (((r.1*r.2:ℕ):ℝ))⁻¹ = (r.1:ℝ)⁻¹*(r.2:ℝ)⁻¹ := by
      rw [Nat.cast_mul, mul_inv_rev, mul_comm]
    simp_rw [flip]
    rw [sum_product]
    simp_rw [← mul_sum, ← sum_mul]
    exact mul_le_mul left right (by positivity) (sum_nonneg fun _ _ => by positivity)
  calc
    _ ≤ (C*ratio)*halfTableVolume n Z :=
      mul_le_mul_of_nonneg_right (floor_word (by omega)) (volume_nonneg' n Z)
    _ = C*(ratio*halfTableVolume n Z) := mul_assoc ..
    _ ≤ C*halfTableVolume n v := mul_le_mul_of_nonneg_left
      (FineD9.relVolume_of_ratio (SchoenfeldUpstream.quarterVolumeRatio_schoenfeld TailPrimeInputsRH.rh)
        (n := n) (by omega : 160 ≤ Z) hv) (by dsimp [C]; positivity)
    _ ≤ R*halfTableVolume n v := mul_le_mul_of_nonneg_right compare (volume_nonneg' n v)
    _ = _ := by unfold halfTableVolume; ring

theorem first_box_word : harmonicWord 193 196 (mass 772 784) (mass 784 800) = 2698210751 := by
  decide +kernel

theorem first_box (n : ℕ) :
    profileValue 2698210751*halfTableVolume n 193 ≤
      (halfRadius n:ℝ)*(∑ d ∈ ((FinePrimeMass.block 772 784) ×ˢ (FinePrimeMass.block 784 800)).image
        (fun r => (r.1*r.2:ℕ)), (d:ℝ)⁻¹)*LegendreP2.BlockSieve.V (quarterPrefix 196) := by
  have h := harmonic_sound (n:=n) (Z:=193) (v:=196) (by decide) (by decide)
    (P:=FinePrimeMass.block 772 784) (Q:=FinePrimeMass.block 784 800)
    (fun r hr => by
      change r ∈ AdaptiveD9VariablePairScore.box 193 48 49 at hr
      exact AdaptivePairHarmonic.ordered (by decide : 47 ≤ 48) (by decide : 48 < 49) r
        (old_box (Z:=193) (p:=48) (q:=49) (by decide) (by decide) hr))
    (mass_sound (by decide : 760 ≤ 772) (by decide : 772 ≤ 784))
    (mass_sound (by decide : 760 ≤ 784) (by decide : 784 ≤ 800))
  exact Eq.mp (congrArg (fun c : ℕ => profileValue c*halfTableVolume n 193 ≤
      (halfRadius n:ℝ)*(∑ d ∈ ((FinePrimeMass.block 772 784) ×ˢ (FinePrimeMass.block 784 800)).image
        (fun r => (r.1*r.2:ℕ)), (d:ℝ)⁻¹)*LegendreP2.BlockSieve.V (quarterPrefix 196)) first_box_word) h

#print axioms lowerWord_sound
#print axioms mass_sound
#print axioms harmonic_sound
#print axioms first_box

end

end OppermannP2.AdaptiveD9IntegratedReciprocal
