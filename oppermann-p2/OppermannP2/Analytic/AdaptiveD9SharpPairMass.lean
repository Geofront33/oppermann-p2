import OppermannP2.Analytic.AdaptiveD9SharpMass
import OppermannP2.Analytic.AdaptivePairHarmonic

/-! Lower-bounded quarter-bit prime masses for the selected pair boxes,
using the signed finite estimate and the stronger Schoenfeld range. -/

namespace OppermannP2.AdaptiveD9SharpPairMass

open Finset Real MeasureTheory LegendreP2
open LegendreP2.DusartReduction
open LegendreP2.DyadicPrimeMass (Theta4 log_bounds)
open ExplicitPrimeEstimates (ThetaRoot)
open AdaptiveD9SharpMass (StrongTheta)
open HalfTable (scale halfTableVolume)
open AdaptivePairHarmonic (lower cut box)
open private short_reciprocal from OppermannP2.Analytic.AdaptiveD9SharpMass
open private round_div from OppermannP2.Analytic.PrimeMass
open private sum_over_quarters from OppermannP2.FineD9
open private relVolume volume_nonneg' from OppermannP2.FineD9Pairs
open private orderedPairs_injective from OppermannP2.Analytic.AdaptiveWindow

set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

noncomputable section

private theorem root_lower (root : ThetaRoot) {a b L : ℝ}
    (ha : (2:ℝ)^47 ≤ a) (hab : a ≤ b) (hb : b ≤ (2:ℝ)^63)
    (hl : 26 ≤ L) (hlog : L ≤ log a) (short : log (b/a) ≤ 0.7) :
    -(5/(L*(2:ℝ)^23)) ≤ D b-D a := by
  have a1 : 1 < a := (by norm_num : (1:ℝ) < 2^47).trans_le ha
  have ap := zero_lt_one.trans a1
  have bp := ap.trans_le hab
  have lp : 0 < L := by linarith
  have low : (1427:ℝ) ≤ a := (by norm_num : (1427:ℝ) ≤ 2^47).trans ha
  have upper : b ≤ (10:ℝ)^19 := hb.trans (by norm_num)
  let R : ℝ := 1/(L*(2:ℝ)^23)
  have rp : 0 ≤ R := by dsimp [R]; positivity
  have localBounds (t : ℝ) (ht : t∈Set.Icc a b) :
      -(2*sqrt t) ≤ E t ∧ E t ≤ 0 := by
    obtain ⟨lo,hi⟩ := root t (low.trans ht.1) (ht.2.trans upper)
    exact ⟨by linarith only [lo,sqrt_nonneg t],hi⟩
  have tlog (t : ℝ) (ht : t∈Set.Icc a b) : L ≤ log t := hlog.trans (log_le_log ap ht.1)
  have tsqrt (t : ℝ) (ht : t∈Set.Icc a b) : (2:ℝ)^23 ≤ sqrt t := by
    have tt := ha.trans ht.1
    apply (Real.le_sqrt (by positivity) (ap.trans_le ht.1).le).mpr
    exact (by norm_num : ((2:ℝ)^23)^2 ≤ 2^47).trans tt
  have invBound (t : ℝ) (ht : t∈Set.Icc a b) : 1/(log t*sqrt t) ≤ R :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul (tlog t ht) (tsqrt t ht) (by positivity) (lp.trans_le (tlog t ht)).le)
  have edge (t : ℝ) (ht : t∈Set.Icc a b) : -2*R ≤ g t*E t ∧ g t*E t ≤ 0 := by
    have tp := ap.trans_le ht.1
    have tl := lp.trans_le (tlog t ht)
    have ts := sqrt_pos_of_pos tp
    have ng : 0 ≤ g t := by unfold g; positivity
    refine ⟨?_,mul_nonpos_of_nonneg_of_nonpos ng (localBounds t ht).2⟩
    calc
      _ ≤ -(2*(1/(log t*sqrt t))) := by linarith only [invBound t ht]
      _ = g t*(-(2*sqrt t)) := by
        unfold g
        field_simp [tp.ne',tl.ne',ts.ne']
        nlinarith only [sq_sqrt tp.le]
      _ ≤ _ := mul_le_mul_of_nonneg_left (localBounds t ht).1 ng
  have kernelLower (t : ℝ) (ht : t∈Set.Icc a b) : -(4*R)*t⁻¹ ≤ kernel t*E t := by
    have tp := ap.trans_le ht.1
    have tl := lp.trans_le (tlog t ht)
    have ts := sqrt_pos_of_pos tp
    have nk : 0 ≤ kernel t := by unfold kernel; positivity
    have kern : kernel t ≤ 2/(t^2*log t) := by
      unfold kernel
      apply (le_div_iff₀ (by positivity : 0<t^2*log t)).mpr
      field_simp [tp.ne',tl.ne']
      linarith only [tlog t ht, hl]
    calc
      _ ≤ (-(4*(1/(log t*sqrt t))))*t⁻¹ :=
        mul_le_mul_of_nonneg_right (by linarith only [invBound t ht]) (by positivity)
      _ = (2/(t^2*log t))*(-(2*sqrt t)) := by
        field_simp [tp.ne',tl.ne',ts.ne']
        nlinarith only [sq_sqrt tp.le]
      _ ≤ kernel t*(-(2*sqrt t)) := mul_le_mul_of_nonpos_right kern (neg_nonpos.mpr (by positivity))
      _ ≤ _ := mul_le_mul_of_nonneg_left (localBounds t ht).1 nk
  have inside (t : ℝ) (ht : t∈Set.uIcc a b) : t∈Set.Icc a b := by rwa [Set.uIcc_of_le hab] at ht
  have cont : ContinuousOn kernel (Set.uIcc a b) := by
    intro t ht
    have tp := ap.trans_le (inside t ht).1
    have tl := lp.trans_le (tlog t (inside t ht))
    unfold kernel
    fun_prop (disch := positivity)
  have intr : IntervalIntegrable (fun t => kernel t*E t) volume a b :=
    (Chebyshev.theta_mono.intervalIntegrable.sub (continuous_id.intervalIntegrable a b)).continuousOn_mul cont
  have invcont : ContinuousOn (fun t : ℝ => -(4*R)*t⁻¹) (Set.uIcc a b) := by
    intro t ht
    have tp := ap.trans_le (inside t ht).1
    fun_prop (disch := positivity)
  have integrated : -(4*R)*0.7 ≤ ∫ t in a..b,kernel t*E t := calc
    _ ≤ -(4*R)*log (b/a) := mul_le_mul_of_nonpos_left short (by linarith only [rp])
    _ = ∫ t in a..b,-(4*R)*t⁻¹ := by
      rw [intervalIntegral.integral_const_mul,integral_inv (Set.notMem_uIcc_of_lt ap bp)]
    _ ≤ _ := intervalIntegral.integral_mono_on hab invcont.intervalIntegrable intr kernelLower
  have da := difference a1 hab
  have ans : -5*R ≤ D b-D a :=
    by linarith only [da, (edge a ⟨le_rfl,hab⟩).2, (edge b ⟨hab,le_rfl⟩).1, integrated, rp]
  dsimp [R] at ans
  convert ans using 1
  ring

private def errorWord (q : ℕ) : ℕ :=
  let L := 69*q/400
  if q < 252 then Elementary.up (5*scale) (L*2^23) else Elementary.up (4*scale) (L^5)

def quarterWord (q : ℕ) : ℕ := (scale/q - Elementary.up scale (2*q^2)) - errorWord q

private theorem quarter_sound (root : ThetaRoot) (strong : StrongTheta) {q : ℕ} (hq : 190 ≤ q) :
    (quarterWord q:ℝ)/scale ≤ ∑ p ∈ FinePrimeMass.block (4*q) (4*(q+1)), (p:ℝ)⁻¹ := by
  let a := FinePrimeMass.boundary (4*q)
  let b := FinePrimeMass.boundary (4*(q+1))
  let L : ℝ := ((69*q/400:ℕ):ℝ)
  have geom : 26 ≤ 69*(4*q)/1600 := by omega
  obtain ⟨ha,hab,hlog,short,ratio⟩ := FinePrimeMass.block_geometry
    (by omega : 4*q < 4*(q+1)) (by omega) geom
  change 2 ≤ a at ha
  change a ≤ b at hab
  change log (b/a) ≤ 0.7 at short
  have lh : 26 ≤ L := by dsimp [L]; exact_mod_cast (show 26 ≤ 69*q/400 by omega)
  have base : L ≤ log a := by simpa only [show 69*(4*q)/1600=69*q/400 by omega] using hlog
  have qPos : 0 < (q:ℝ) := Nat.cast_pos.mpr (by omega)
  have rat : log (log b)-log (log a) = log (1+1/(q:ℝ)) := by
    refine ratio.trans ?_
    push_cast
    congr 1
    field_simp [qPos.ne']
    ring
  let c : ℝ := if q < 252 then 5/(L*(2:ℝ)^23) else 4/L^5
  have err : -c ≤ D b-D a := by
    unfold c
    split_ifs with here
    · have start : (2:ℝ)^47 ≤ a := by
        unfold a FinePrimeMass.boundary
        rw [←Real.rpow_natCast]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have h : (190:ℝ) ≤ q := by exact_mod_cast hq
        push_cast
        linarith
      have stop : b ≤ (2:ℝ)^63 := by
        unfold b FinePrimeMass.boundary
        rw [←Real.rpow_natCast]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have h : (q:ℝ) ≤ 251 := by exact_mod_cast (show q ≤ 251 by omega)
        push_cast
        linarith
      exact root_lower root start hab stop lh base short
    · have start : (2:ℝ)^63 ≤ a := by
        unfold a FinePrimeMass.boundary
        rw [←Real.rpow_natCast]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have h : (252:ℝ) ≤ q := by exact_mod_cast (show 252 ≤ q by omega)
        push_cast
        linarith
      exact (abs_le.mp (short_reciprocal strong start hab lh base short)).1
  have lo := (log_bounds (by positivity : 0 ≤ 1/(q:ℝ))).1
  let S := ∑ p ∈ FinePrimeMass.block (4*q) (4*(q+1)), (p:ℝ)⁻¹
  have integral : S = Cutpoints.cumulative ⌊b⌋₊ - Cutpoints.cumulative ⌊a⌋₊ := by
    change (∑ p ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime,(p:ℝ)⁻¹) = _
    simpa only [one_div] using PrimeMass.bin_eq (Nat.floor_mono hab)
  unfold D at err
  have env : 1/(q:ℝ)-1/(2*(q:ℝ)^2)-c ≤ S := by
    have odd : (1/(q:ℝ))^2/2 = 1/(2*(q:ℝ)^2) := by ring
    rw [odd] at lo
    linarith only [err,lo,integral,rat]
  have sp : 0 < (scale:ℝ) := by norm_num [scale]
  have boxError : (scale:ℝ)*c ≤ (errorWord q:ℝ) := by
    unfold c errorWord
    split_ifs with here
    · have h := (round_div (5*scale) ((69*q/400)*2^23) (by omega)).2
      push_cast at h
      convert h using 1
      dsimp [L]
      norm_num
      ring
    · have h := (round_div (4*scale) ((69*q/400)^5) (pow_pos (by omega : 0 < 69*q/400) 5)).2
      push_cast at h
      convert h using 1
      dsimp [L]
      ring
  have linear := (round_div scale q (by omega)).1
  have quad := (round_div scale (2*q^2) (by positivity)).2
  push_cast at quad
  by_cases pos : Elementary.up scale (2*q^2)+errorWord q ≤ scale/q
  · apply (div_le_iff₀ sp).mpr
    have combine := mul_le_mul_of_nonneg_left env sp.le
    unfold quarterWord
    rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
    have quad' : (scale:ℝ)*(1/(2*(q:ℝ)^2)) ≤ Elementary.up scale (2*q^2) := by
      simpa only [div_eq_mul_inv, one_mul] using quad
    have linear' : ((scale/q:ℕ):ℝ) ≤ (scale:ℝ)*(1/(q:ℝ)) := by
      simpa only [div_eq_mul_inv, one_mul] using linear
    linarith only [combine,quad',linear',boxError]
  · have zero : quarterWord q = 0 := by unfold quarterWord; omega
    rw [zero,Nat.cast_zero,zero_div]
    exact sum_nonneg (fun _ _ => by positivity)

def mass (lo hi : ℕ) : ℕ := ∑ i ∈ Ico lo hi, quarterWord i

def word (p q : ℕ) : ℕ :=
  mass (lower p) (cut p) * mass (4*q) (cut q) * 190 * 27^4 /
    (scale * cut p * (27^4+11))

private theorem mass_sound (root : ThetaRoot) (strong : StrongTheta) {lo hi : ℕ}
    (large : 190 ≤ lo) (order : lo ≤ hi) :
    (mass lo hi:ℝ)/scale ≤ ∑ r ∈ FinePrimeMass.block (4*lo) (4*hi), (r:ℝ)⁻¹ := by
  rw [sum_over_quarters _ _ order, mass, Nat.cast_sum, sum_div]
  exact sum_le_sum fun q hq => quarter_sound root strong (large.trans (mem_Ico.mp hq).1)

private theorem reciprocal_product (root : ThetaRoot) (strong : StrongTheta) {p q : ℕ} (hp : 47 ≤ p) (pq : p < q) :
    ((mass (lower p) (cut p):ℝ)/scale) * ((mass (4*q) (cut q):ℝ)/scale) ≤
      ∑ d ∈ (box p q).image (fun r => (r.1*r.2:ℕ)), (d:ℝ)⁻¹ := by
  classical
  rw [sum_image (orderedPairs_injective (AdaptivePairHarmonic.ordered hp pq))]
  have flip (x : ℕ×ℕ) : (((x.1*x.2:ℕ):ℝ))⁻¹ = (x.1:ℝ)⁻¹*(x.2:ℝ)⁻¹ := by
    rw [Nat.cast_mul, mul_inv_rev, mul_comm]
  simp_rw [flip]
  change _ ≤ ∑ r ∈ FinePrimeMass.block (4*lower p) (4*cut p) ×ˢ
    FinePrimeMass.block (16*q) (4*cut q), ((r.1:ℝ)⁻¹ * (r.2:ℝ)⁻¹)
  rw [sum_product]
  simp_rw [← mul_sum, ← sum_mul]
  exact mul_le_mul
    (mass_sound root strong (by unfold lower; omega : 190 ≤ lower p) (by unfold lower cut; omega : lower p ≤ cut p))
    (by simpa only [show 4*(4*q) = 16*q by ring] using
      mass_sound root strong (by omega : 190 ≤ 4*q) (by unfold cut; omega : 4*q ≤ cut q))
    (by positivity) (sum_nonneg fun _ _ => by positivity)

private theorem floor_word {p q : ℕ} :
    AdaptiveWords.profileValue (word p q) ≤
      ((mass (lower p) (cut p):ℝ)/scale) * ((mass (4*q) (cut q):ℝ)/scale) *
      ((190:ℝ)/cut p * (27^4/(27^4+11))) := by
  let d : ℕ := scale * cut p * (27^4+11)
  let k : ℕ := mass (lower p) (cut p) * mass (4*q) (cut q) * 190 * 27^4
  have pos : 0 < (d:ℝ) := by dsimp [d, scale]; positivity
  have scalePos : 0 < (scale:ℝ) := by norm_num [scale]
  have cutPos : 0 < (cut p:ℝ) := by positivity
  have f : (word p q:ℝ) ≤ (k:ℝ)/d := (le_div_iff₀ pos).mpr (by
    exact_mod_cast (show word p q*d ≤ k from Nat.div_mul_le_self k d))
  have value : AdaptiveWords.profileValue (word p q) = (word p q:ℝ)/scale := by
    norm_num [AdaptiveWords.profileValue, scale]
  rw [value]
  refine (div_le_div_of_nonneg_right f scalePos.le).trans_eq ?_
  dsimp only [k,d]
  push_cast
  field_simp
  ring

/-- The archive's first rounding is a lower bound on the sieve's reciprocal main term. -/
theorem word_sound (theta : Theta4) (root : ThetaRoot) (strong : StrongTheta) {n p q : ℕ}
    (hp : 47 ≤ p) (pq : p < q) :
    AdaptiveWords.profileValue (word p q) * halfTableVolume n 190 ≤
      (halfRadius n:ℝ) *
        (∑ d ∈ (box p q).image (fun r => (r.1*r.2:ℕ)), (d:ℝ)⁻¹) *
        BlockSieve.V (HalfTable.quarterPrefix (cut p)) := by
  let m : ℝ := ((mass (lower p) (cut p):ℝ)/scale) * ((mass (4*q) (cut q):ℝ)/scale)
  let r : ℝ := (190:ℝ)/cut p * (27^4/(27^4+11))
  let h : ℝ := ∑ d ∈ (box p q).image (fun x => (x.1*x.2:ℕ)), (d:ℝ)⁻¹
  calc
    _ ≤ (m*r)*halfTableVolume n 190 :=
      mul_le_mul_of_nonneg_right floor_word (volume_nonneg' n 190)
    _ = m*(r*halfTableVolume n 190) := mul_assoc ..
    _ ≤ m*halfTableVolume n (cut p) := mul_le_mul_of_nonneg_left
      (relVolume theta root (n := n) (z := 190) (v := cut p) (by decide) (by unfold cut; omega)) (by dsimp [m]; positivity)
    _ ≤ h*halfTableVolume n (cut p) := mul_le_mul_of_nonneg_right
      (reciprocal_product root strong hp pq) (volume_nonneg' _ _)
    _ = _ := by unfold halfTableVolume; ring

end
end OppermannP2.AdaptiveD9SharpPairMass
