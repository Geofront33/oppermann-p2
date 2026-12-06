import OppermannP2.Analytic.AdaptiveD9SharpPairMass

/-! The stronger reciprocal lower bound on one sixteenth-bit bin. -/

namespace OppermannP2.AdaptiveD9SharpFinePair

open Finset Real MeasureTheory LegendreP2
open LegendreP2.DusartReduction
open LegendreP2.DyadicPrimeMass (Theta4 log_bounds)
open ExplicitPrimeEstimates (ThetaRoot)
open AdaptiveD9SharpMass (StrongTheta)
open HalfTable (scale halfTableVolume Bounds Table quarterPrefix)
open FineD9 (rangePairs pairs rangePairAddress rangePairCutoff pairAddress pairCutoff maxReciprocalWord)
open private short_reciprocal from OppermannP2.Analytic.AdaptiveD9SharpMass
open private root_lower from OppermannP2.Analytic.AdaptiveD9SharpPairMass
open private round_div from OppermannP2.Analytic.PrimeMass
open private Qpos reciprocal_upper lt_pair_of_ranges twice_ordered reciprocal_offDiag
  refund_tile relVolume volume_nonneg' from OppermannP2.FineD9Pairs

noncomputable section

set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

private def fineError (q : ℕ) : ℕ :=
  let L := 69*q/1600
  if q < 1008 then Elementary.up (5*scale) (L*2^23) else Elementary.up (4*scale) (L^5)

def fineMassWord (q : ℕ) : ℕ := (scale/q - Elementary.up scale (2*q^2)) - fineError q

theorem mass_sound (root : ThetaRoot) (strong : StrongTheta) {q : ℕ} (hq : 760 ≤ q) :
    (fineMassWord q:ℝ)/scale ≤ ∑ p ∈ FinePrimeMass.block (q) ((q+1)), (p:ℝ)⁻¹ := by
  let a := FinePrimeMass.boundary (q)
  let b := FinePrimeMass.boundary ((q+1))
  let L : ℝ := ((69*q/1600:ℕ):ℝ)
  have geom : 26 ≤ 69*(q)/1600 := by omega
  obtain ⟨ha,hab,hlog,short,ratio⟩ := FinePrimeMass.block_geometry
    (by omega : q < (q+1)) (by omega) geom
  change 2 ≤ a at ha
  change a ≤ b at hab
  change log (b/a) ≤ 0.7 at short
  have lh : 26 ≤ L := by dsimp [L]; exact_mod_cast (show 26 ≤ 69*q/1600 by omega)
  have base : L ≤ log a := hlog
  have qPos : 0 < (q:ℝ) := Nat.cast_pos.mpr (by omega)
  have rat : log (log b)-log (log a) = log (1+1/(q:ℝ)) := by
    refine ratio.trans ?_
    push_cast
    congr 1
    ring
  let c : ℝ := if q < 1008 then 5/(L*(2:ℝ)^23) else 4/L^5
  have err : -c ≤ D b-D a := by
    unfold c
    split_ifs with here
    · have start : (2:ℝ)^47 ≤ a := by
        unfold a FinePrimeMass.boundary
        rw [←Real.rpow_natCast]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have h : (760:ℝ) ≤ q := by exact_mod_cast hq
        push_cast
        linarith
      have stop : b ≤ (2:ℝ)^63 := by
        unfold b FinePrimeMass.boundary
        rw [←Real.rpow_natCast]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have h : (q:ℝ) ≤ 1007 := by exact_mod_cast (show q ≤ 1007 by omega)
        push_cast
        linarith
      exact root_lower root start hab stop lh base short
    · have start : (2:ℝ)^63 ≤ a := by
        unfold a FinePrimeMass.boundary
        rw [←Real.rpow_natCast]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have h : (1008:ℝ) ≤ q := by exact_mod_cast (show 1008 ≤ q by omega)
        push_cast
        linarith
      exact (abs_le.mp (short_reciprocal strong start hab lh base short)).1
  have lo := (log_bounds (by positivity : 0 ≤ 1/(q:ℝ))).1
  let S := ∑ p ∈ FinePrimeMass.block (q) ((q+1)), (p:ℝ)⁻¹
  have integral : S = Cutpoints.cumulative ⌊b⌋₊ - Cutpoints.cumulative ⌊a⌋₊ := by
    change (∑ p ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime,(p:ℝ)⁻¹) = _
    simpa only [one_div] using PrimeMass.bin_eq (Nat.floor_mono hab)
  unfold D at err
  have env : 1/(q:ℝ)-1/(2*(q:ℝ)^2)-c ≤ S := by
    have odd : (1/(q:ℝ))^2/2 = 1/(2*(q:ℝ)^2) := by ring
    rw [odd] at lo
    linarith only [err,lo,integral,rat]
  have sp : 0 < (scale:ℝ) := by norm_num [scale]
  have boxError : (scale:ℝ)*c ≤ (fineError q:ℝ) := by
    unfold c fineError
    split_ifs with here
    · have h := (round_div (5*scale) ((69*q/1600)*2^23) (by omega)).2
      push_cast at h
      convert h using 1
      dsimp [L]
      norm_num
      ring
    · have h := (round_div (4*scale) ((69*q/1600)^5) (pow_pos (by omega : 0 < 69*q/1600) 5)).2
      push_cast at h
      convert h using 1
      dsimp [L]
      ring
  have linear := (round_div scale q (by omega)).1
  have quad := (round_div scale (2*q^2) (by positivity)).2
  push_cast at quad
  by_cases pos : Elementary.up scale (2*q^2)+fineError q ≤ scale/q
  · apply (div_le_iff₀ sp).mpr
    have combine := mul_le_mul_of_nonneg_left env sp.le
    unfold fineMassWord
    rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
    have quad' : (scale:ℝ)*(1/(2*(q:ℝ)^2)) ≤ Elementary.up scale (2*q^2) := by
      simpa only [div_eq_mul_inv, one_mul] using quad
    have linear' : ((scale/q:ℕ):ℝ) ≤ (scale:ℝ)*(1/(q:ℝ)) := by
      simpa only [div_eq_mul_inv, one_mul] using linear
    linarith only [combine,quad',linear',boxError]
  · have zero : fineMassWord q = 0 := by unfold fineMassWord; omega
    rw [zero,Nat.cast_zero,zero_div]
    exact sum_nonneg (fun _ _ => by positivity)

private theorem reciprocal_lower (root : ThetaRoot) (strong : StrongTheta) {a b : ℕ}
    (order : a = b ∨ a+1 ≤ b) (la : 760 ≤ a) (lb : 760 ≤ b) :
    ((fineMassWord a : ℝ) / scale) *
        ((↑(fineMassWord b - if a = b then maxReciprocalWord a else 0) : ℝ) / scale) /
        (if a = b then 2 else 1 : ℝ) ≤
      ∑ r ∈ rangePairs 1 a b, (r.1 : ℝ)⁻¹ * (r.2 : ℝ)⁻¹ := by
  classical
  have ha : 16 < a := by omega
  let f := fun p : ℕ => (p : ℝ)⁻¹
  let B := FinePrimeMass.block a (a+1)
  let L := (fineMassWord a : ℝ) / scale
  have hL : L ≤ ∑ p ∈ B, f p := mass_sound root strong la
  have hn : 0 ≤ L := by dsimp [L]; positivity
  by_cases eq : a = b
  · subst b
    simp only [ite_true]
    let C := (↑(fineMassWord a - maxReciprocalWord a) : ℝ) / scale
    have hc : 0 ≤ C := by dsimp [C]; positivity
    have hDiff (p : ℕ) (hp : p ∈ B) : C ≤ (∑ q ∈ B, f q) - f p := by
      by_cases size : maxReciprocalWord a ≤ fineMassWord a
      · dsimp only [C]
        rw [Nat.cast_sub size, sub_div]
        exact sub_le_sub hL (reciprocal_upper ha hp)
      · dsimp only [C]
        rw [Nat.sub_eq_zero_of_le (le_of_not_ge size), Nat.cast_zero, zero_div]
        exact sub_nonneg.mpr (single_le_sum (fun q _ => inv_nonneg.mpr (Nat.cast_nonneg q)) hp)
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    change L * C ≤ (∑ r ∈ rangePairs 1 a a, f r.1 * f r.2)*2
    rw [mul_comm _ (2 : ℝ), show rangePairs 1 a a = (B ×ˢ B).filter (fun r => r.1 < r.2) by rfl,
      twice_ordered, reciprocal_offDiag]
    calc
      _ ≤ (∑ p ∈ B, f p) * C := mul_le_mul_of_nonneg_right hL hc
      _ = ∑ p ∈ B, f p * C := sum_mul ..
      _ ≤ _ := sum_le_sum (fun p hp => mul_le_mul_of_nonneg_left (hDiff p hp) (by dsimp [f]; positivity))
  · simp only [ite_eq_right eq, Nat.sub_zero, div_one]
    let B' := FinePrimeMass.block b (b+1)
    have allPairs : rangePairs 1 a b = B ×ˢ B' := by
      unfold rangePairs
      apply filter_true_of_mem
      intro r hr
      exact lt_pair_of_ranges ha (order.resolve_left eq) (mem_product.mp hr).1 (mem_product.mp hr).2
    have hR := mass_sound root strong lb
    rw [allPairs, sum_product]
    change L * ((fineMassWord b : ℝ) / scale) ≤ ∑ p ∈ B, ∑ q ∈ B', f p * f q
    simp only [← mul_sum, ← sum_mul]
    exact mul_le_mul hL hR (by positivity) (sum_nonneg (fun p _ => by dsimp [f]; positivity))

def creditWord (t : Table) (offset z J Y a b : ℕ) : ℕ :=
  let right := fineMassWord b - (if a = b then maxReciprocalWord a else 0)
  let gap := 4 * (J - Y) - ((a+1) + (b+1))
  let ratio := 27 ^ 4
  (fineMassWord a * right * (scale - t false (pairAddress offset a b)) * z * ratio * gap) /
    (scale ^ 2 * pairCutoff a * (ratio + 11) * 4 * Y * (if a = b then 2 else 1))

theorem credit_word_sound (theta : Theta4) (root : ThetaRoot) (strong : StrongTheta)
    {n left width offset z J Y a b : ℕ} {t : Table}
    (hn : 2 ≤ n) (hz : 160 ≤ z) (start : 4*z ≤ a)
    (large : 760 ≤ a) (order : a = b ∨ a+1 ≤ b)
    (ypos : 0 < Y) (jy : Y ≤ J) (live : pairAddress offset a b < width)
    (table : Bounds offset n left width (quarterPrefix (pairCutoff a)) t) :
    (creditWord t offset z J Y a b : ℝ) * Y * halfTableVolume n z ≤
      (scale : ℝ) * ∑ r ∈ rangePairs 1 a b, SieveMass.pairRefundMass n left J Y r := by
  let v := pairCutoff a
  let err := t false (pairAddress offset a b)
  let right := fineMassWord b - (if a = b then maxReciprocalWord a else 0)
  let gap := 4 * (J - Y) - ((a+1) + (b+1))
  let c := (gap : ℝ) / 4
  let diag : ℕ := if a = b then 2 else 1
  let R := ((fineMassWord a : ℝ) / scale) * ((right : ℝ) / scale) / (diag : ℝ)
  have minCut : z ≤ v := by dsimp [v, pairCutoff, rangePairCutoff]; omega
  have vpos : 0 < (v : ℝ) := by exact_mod_cast (show 0 < v by omega)
  have yposR : 0 < (Y : ℝ) := Nat.cast_pos.mpr ypos
  have dp : 0 < diag := by dsimp [diag]; split_ifs <;> decide
  have dpos : 0 < (diag : ℝ) := Nat.cast_pos.mpr dp
  have hnR : 0 ≤ R := by dsimp only [R]; positivity
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  have ab : a ≤ b := by omega
  have lo := reciprocal_lower root strong order large (large.trans ab)
  have loR : R ≤ ∑ r ∈ rangePairs 1 a b, (r.1 : ℝ)⁻¹ * (r.2 : ℝ)⁻¹ := by
    simpa only [R, right, diag, Nat.cast_ite, Nat.cast_ofNat, Nat.cast_one] using lo
  by_cases fits : err ≤ scale
  · have good : 0 ≤ (1 - (err : ℝ) / scale) :=
      sub_nonneg.mpr ((div_le_one Qpos).mpr (Nat.cast_le.mpr fits))
    have lower := refund_tile (d := 1) (e := 1) (v := pairCutoff a) hn
      (by omega : 640 ≤ a) ab jy (Nat.le_refl _) live table
    change halfTableVolume n v * (1 - (err : ℝ) / scale) *
        (c * ∑ r ∈ rangePairs 1 a b, (r.1 : ℝ)⁻¹ * (r.2 : ℝ)⁻¹) ≤ _ at lower
    have combined : R * (halfTableVolume n v * (1 - (err : ℝ) / scale) * c) ≤
          ∑ r ∈ rangePairs 1 a b, SieveMass.pairRefundMass n left J Y r := calc
      _ ≤ (∑ r ∈ rangePairs 1 a b, (r.1 : ℝ)⁻¹ * (r.2 : ℝ)⁻¹) *
          (halfTableVolume n v * (1 - (err : ℝ) / scale) * c) :=
        mul_le_mul_of_nonneg_right loR (mul_nonneg (mul_nonneg (volume_nonneg' n v) good) hc)
      _ = halfTableVolume n v * (1 - (err : ℝ) / scale) *
          (c * ∑ r ∈ rangePairs 1 a b, (r.1 : ℝ)⁻¹ * (r.2 : ℝ)⁻¹) := by ring
      _ ≤ _ := lower
    let top := fineMassWord a * right * (scale - err) * z * 27^4 * gap
    let bottom := scale^2 * v * (27^4 + 11) * 4 * Y * diag
    have pos : 0 < bottom := by
      dsimp only [bottom]
      have : 0 < v := by omega
      have : 0 < scale := by decide
      positivity
    have floor : (creditWord t offset z J Y a b : ℝ) ≤ (top : ℝ) / bottom := by
      change ((top / bottom : ℕ) : ℝ) ≤ _
      exact (le_div_iff₀ (Nat.cast_pos.mpr pos)).mpr (by exact_mod_cast Nat.div_mul_le_self top bottom)
    have hV := relVolume theta root (n := n) hz minCut
    calc
      _ ≤ ((top : ℝ) / bottom) * Y * halfTableVolume n z :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right floor yposR.le) (volume_nonneg' n z)
      _ = (scale : ℝ) * (R * ((((z : ℝ) / v * (27^4 / (27^4+11))) * halfTableVolume n z) *
          (1 - (err : ℝ) / scale) * c)) := by
        dsimp only [top,bottom,R,c]
        push_cast [Nat.cast_sub fits]
        field_simp [Qpos.ne', vpos.ne', yposR.ne', dpos.ne']
        try ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hV good) hc) hnR).trans combined) Qpos.le
  · have zero : scale - err = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge fits)
    have word : creditWord t offset z J Y a b = 0 := by
      dsimp [creditWord, err] at *
      simp only [zero, mul_zero, zero_mul, Nat.zero_div]
    rw [word, Nat.cast_zero, zero_mul, zero_mul]
    exact mul_nonneg Qpos.le (sum_nonneg (fun r _ =>
      mul_nonneg (le_max_left _ _) (SieveMass.cofactorMass_nonneg ..)))


end
end OppermannP2.AdaptiveD9SharpFinePair
