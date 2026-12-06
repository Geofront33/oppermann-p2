import OppermannP2.Analytic.HeadTail.MonotoneHighMarkScalar1500Audit
import OppermannP2.Analytic.HeadTail.MonotoneHighMarkBoxAudit
import OppermannP2.Analytic.HeadTail.PrefixPurePaymentAudit
import OppermannP2.Analytic.HeadTail.PrefixRectangleAudit
import Batteries.Tactic.OpenPrivate

/-! A single all-ray payment for high marks, with no rank comparison fee. -/

namespace OppermannP2.MonotoneHighMarkRayAudit

open Finset Real TentTailCount ScoreSievePhysical
open PrefixPurePrice PrefixPureRay PrefixCrossedConstantsAudit
open MonotoneHighMarkBoxAudit MonotoneHighMarkScalar1500Audit
open ScoreSieveShiftedMass (triangularMean mean_mono mean_const shiftWidth)
open private weighted_eta_cap from OppermannP2.Analytic.HeadTail.PrefixPurePaymentAudit
open private M dyad from OppermannP2.Analytic.HeadTail.PrefixPureGeometryAudit

noncomputable section

/-- Entire-ray pure contribution, after paying the one shifted rank
comparison and the mark coefficient. -/
private theorem high_payment (T : Finset (ℕ×ℕ)) (S : (ℕ×ℕ) → ℝ)
    {h r V0 : ℝ} (height : 1821 ≤ h)
    (rad : 0.4851*(2:ℝ)^(h/2) ≤ r)
    (volume : 0.56/(0.124*(h*log 2)) ≤ V0)
    (degree : ∀ k∈T,(k.1:ℝ)+k.2 ≤ 0.55*h)
    (short : ∀ k∈T,(k.2:ℝ) ≤ 0.0875*h)
    (marked : ∀ k∈T,2*(k.1:ℝ)+k.2 ≤ 2*(14/29)*h)
    (box_price : ∀ k∈T,S k ≤ 0.054 * (r/2 * primeEta (h*log 2) * (D r k+V h r k))) :
    (∑ k∈T,S k) ≤ 0.000017*(r*V0) := by
  let L := h*log 2
  let J : ℝ := 5.55
  let w := 0.74*primeEta L
  have lp : 0<L := lt_of_lt_of_le (by norm_num) (height_log_window height).1
  have rp : 0<r := (show 0 < 0.4851*(2:ℝ)^(h/2) by positivity).trans_le rad
  have j0 : 0 ≤ J := by norm_num [J]
  have jcap : J ≤ 5.55*(h/1821) := by dsimp [J]; linarith only [height]
  have w0 : 0≤w := by dsimp [w,primeEta]; positivity
  have feeBound := fee_le height j0 jcap w0
    (weighted_eta_cap (height_log_window height).1)
  have bound := geometric_price_sum T height rad degree short marked
  let g := (10.05*10.9/0.4851)*(h/1821)*(0.0875*h+1)*(2:ℝ)^(-(1/58:ℝ)*h)+
    1400*(h+1)^2*(2:ℝ)^(-(0.040625:ℝ)*h)
  have total : (∑ k∈T,S k) ≤ 0.054 * (r/2 * primeEta L) * (∑ k∈T,(D r k+V h r k)) := by
    rw [mul_sum]
    exact sum_le_sum fun k hk => (box_price k hk).trans_eq (by ring)
  have loss : (0.74*J)*(∑ k∈T,S k) ≤ 0.054 * (r/L)*0.0056 := by
    calc
      _ ≤ (0.74*J) * (0.054*(r/2 * primeEta L)*(∑ k∈T,(D r k+V h r k))) :=
        mul_le_mul_of_nonneg_left total (by positivity)
      _ = (0.054*(r/2*J*w)) * (∑ k∈T,(D r k+V h r k)) := by dsimp only [w]; ring
      _ ≤ (0.054*(r/2*J*w)) * (2*g) := mul_le_mul_of_nonneg_left bound (by positivity)
      _ = (0.054*(r/L))*fee h J w := by
        unfold fee
        dsimp only [g]
        change 0.054 * (r/2*J*w) * (2*_) = (0.054*(r/L))*(L*J*w*_)
        field_simp [lp.ne']
      _ ≤ _ := by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left feeBound
          (show 0 ≤ 0.054*(r/L) by positivity)
  have factor : (0:ℝ) < 0.74*J := by norm_num [J]
  have main : (∑ k∈T,S k) ≤ (0.054*(r/L)*0.0056)/(0.74*J) :=
    (le_div_iff₀ factor).mpr (by rwa [mul_comm (∑ k∈T,S k)])
  calc
    _ ≤ (0.054*(r/L)*0.0056)/(0.74*J) := main
    _ = ((0.054*0.0056)/(0.74*J))*(r/L) := by ring
    _ ≤ (0.000017*(0.56/0.124))*(r/L) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      norm_num [J]
    _ = 0.000017*(r*(0.56/(0.124*L))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left volume rp.le) (by norm_num)

/-- A finite family of occupied boxes in long-short coordinates. The
ordinary divisor is kept intact in every box. -/
theorem on_ray {n A B : ℕ} {h : ℝ}
    (theta : LegendreP2.DyadicPrimeMass.Theta4) (hn : 2 ≤ n)
    (ha : n^2 ≤ A) (hab : A ≤ B) (hb : B ≤ n^2+2*n) (wide : 2 ≤ B-A)
    (height : 1821 ≤ h) (heightEq : logReference n = h*log 2)
    (radius : 0.4851*(2:ℝ)^(h/2) ≤ (halfRadius (B-A):ℝ))
    {V0 : ℝ} (volume : 0.56/(0.124*(h*log 2)) ≤ V0)
    (T : Finset (ℕ×ℕ)) (I J : ℕ×ℕ → Finset ℕ)
    (sign : ℕ → ℝ) (rankAt : ℕ → ℕ)
    (long : ∀ k∈T, I k ⊆ Ico (2^k.1) (2*2^k.1))
    (longOdd : ∀ k∈T, ∀ p∈I k, Odd p)
    (short : ∀ k∈T, ∀ d∈J k, 2^k.2 ≤ d ∧ d < 2*2^k.2 ∧ Odd d)
    (marks : ∀ k∈T, ∀ p∈I k,
      p ∈ markedPrimes (logReference n) ∧ exp (0.45*logReference n) ≤ (p:ℝ))
    (signNorm : ∀ k∈T, ∀ d∈J k, |sign d| ≤ 1)
    (degree : ∀ k∈T, (k.1:ℝ)+k.2 ≤ 0.55*h)
    (shortDegree : ∀ k∈T, (k.2:ℝ) ≤ 0.0875*h)
    (weightedDegree : ∀ k∈T, 2*(k.1:ℝ)+k.2 ≤ 2*(14/29)*h) :
    (∑ k∈T, |triangularMean (shiftWidth (logReference n)) (fun s =>
      scoreBox (B-A) A (logReference n) (I k) (J k) sign rankAt s)|) ≤
      0.000017 * ((halfRadius (B-A):ℝ)*V0) := by
  let L := logReference n
  let X := reference n
  let r : ℝ := halfRadius (B-A)
  have xp : 0 < X := by dsimp [X]; positivity
  have height' : 1000 ≤ L := by
    have low := (height_log_window height).1
    change 1000 ≤ logReference n
    rw [heightEq]
    linarith only [low]
  have center : X/2 ≤ (A:ℝ) := by
    have sq : 2*n ≤ n^2 := by simpa only [pow_two] using Nat.mul_le_mul_right n hn
    exact (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr (by
      dsimp only [X]
      exact_mod_cast (show n^2+2*n ≤ A*2 by omega))
  have ⟨start, stop⟩ := PrefixRectangle.actual_window_scale hn ha hab hb (fold := 1) (by decide)
  have scale : (2:ℝ)^h = X := by
    rw [rpow_def_of_pos (by norm_num : (0:ℝ)<2), mul_comm, ← heightEq]
    exact exp_log xp
  apply high_payment T _ height radius volume degree shortDegree weightedDegree
  intro k hk
  let P : ℕ := 2^k.1
  let D0 : ℕ := 2^k.2
  let price : ℝ := 0.054*(r/2 * primeEta (h*log 2) * (D r k+V h r k))
  have ppos : 0 < P := by dsimp [P]; positivity
  have dpos : 0 < D0 := by dsimp [D0]; positivity
  have cap : 4*P*D0 ≤ A := by
    apply PrefixRectangle.moduli_below_center xp height' ppos dpos _ center
    dsimp only [P,D0]
    push_cast
    rw [log_pow, log_pow]
    change _ ≤ (11/20:ℝ)*logReference n
    rw [heightEq, ← add_mul, ← mul_assoc]
    convert mul_le_mul_of_nonneg_right (degree k hk) (log_nonneg (by norm_num : (1:ℝ) ≤ 2)) using 1 <;> ring_nf
  have jcard : (J k).card ≤ D0 := by
    have bound := card_le_card (show J k ⊆ Ico D0 (2*D0) from
      fun d hd => mem_Ico.mpr ⟨(short k hk d hd).1,(short k hk d hd).2.1⟩)
    simpa only [Nat.card_Ico,show 2*D0-D0=D0 by omega] using bound
  have fits (p : ℕ) (hp : p∈I k) (d : ℕ) (hd : d∈J k) :
      0 < p*d ∧ Odd (p*d) ∧ p*d≤A := by
    obtain ⟨pl,pu⟩ := mem_Ico.mp (long k hk hp)
    obtain ⟨dl,du,odd⟩ := short k hk d hd
    refine ⟨Nat.mul_pos (ppos.trans_le pl) (dpos.trans_le dl), (longOdd k hk p hp).mul odd, ?_⟩
    exact (Nat.mul_le_mul pu.le du.le).trans (by
      calc
        (2*P)*(2*D0) = 4*P*D0 := by ring
        _ ≤ A := cap)
  have atShift (s : ℕ) :
      |scoreBox (B-A) A L (I k) (J k) sign rankAt s| ≤ price := by
    have estimate := box_bound theta height' (X:=X/2) (by positivity) wide ppos dpos
      (I k) (J k) sign rankAt s (long k hk) (short k hk) (marks k hk) jcard
      (signNorm k hk) fits (by simpa [X] using start) (by simpa [X] using stop)
    refine estimate.trans_eq ?_
    unfold price D V
    dsimp only [P,D0,M,dyad,L]
    push_cast
    rw [scale, ← heightEq]
    ring
  have Wpos : 0 < shiftWidth L := by simp [shiftWidth]
  change |triangularMean (shiftWidth L) (scoreBox (B-A) A L (I k) (J k) sign rankAt)| ≤ price
  apply abs_le.mpr
  constructor
  · rw [← mean_const Wpos (-price)]
    exact mean_mono fun u _ v _ => (abs_le.mp (atShift (u+v))).1
  · rw [← mean_const Wpos price]
    exact mean_mono fun u _ v _ => (abs_le.mp (atShift (u+v))).2

/-- A finite family of occupied boxes in long-short coordinates. The
ordinary divisor is kept intact in every box. -/
private theorem on_ray_4455 {n A B : ℕ} {h : ℝ}
    (theta : LegendreP2.DyadicPrimeMass.Theta4) (hn : 2 ≤ n)
    (ha : n^2 ≤ A) (hab : A ≤ B) (hb : B ≤ n^2+2*n) (wide : 2 ≤ B-A)
    (height' : 1000 ≤ logReference n) (heightEq : logReference n = h*log 2)
    (T : Finset (ℕ×ℕ)) (I J : ℕ×ℕ → Finset ℕ)
    (sign : ℕ → ℝ) (rankAt : ℕ → ℕ)
    (long : ∀ k∈T, I k ⊆ Ico (2^k.1) (2*2^k.1))
    (longOdd : ∀ k∈T, ∀ p∈I k, Odd p)
    (short : ∀ k∈T, ∀ d∈J k, 2^k.2 ≤ d ∧ d < 2*2^k.2 ∧ Odd d)
    (marks : ∀ k∈T, ∀ p∈I k,
      p ∈ markedPrimes (logReference n) ∧ exp (0.4455*logReference n) ≤ (p:ℝ))
    (signNorm : ∀ k∈T, ∀ d∈J k, |sign d| ≤ 1)
    (degree : ∀ k∈T, (k.1:ℝ)+k.2 ≤ 0.55*h)
    {cost : ℝ}
    (payment : ∀ S : (ℕ×ℕ) → ℝ,
      (∀ k∈T, S k ≤ 0.063*((halfRadius (B-A):ℝ)/2 * highPrimeEta (h*log 2) *
        (D (halfRadius (B-A)) k+V h (halfRadius (B-A)) k))) →
      ∑ k∈T, S k ≤ cost) :
    (∑ k∈T, |triangularMean (shiftWidth (logReference n)) (fun s =>
      scoreBox (B-A) A (logReference n) (I k) (J k) sign rankAt s)|) ≤
      cost := by
  let L := logReference n
  let X := reference n
  let r : ℝ := halfRadius (B-A)
  have xp : 0 < X := by dsimp [X]; positivity
  have center : X/2 ≤ (A:ℝ) := by
    have sq : 2*n ≤ n^2 := by simpa only [pow_two] using Nat.mul_le_mul_right n hn
    exact (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr (by
      dsimp only [X]
      exact_mod_cast (show n^2+2*n ≤ A*2 by omega))
  have ⟨start, stop⟩ := PrefixRectangle.actual_window_scale hn ha hab hb (fold := 1) (by decide)
  have scale : (2:ℝ)^h = X := by
    rw [rpow_def_of_pos (by norm_num : (0:ℝ)<2), mul_comm, ← heightEq]
    exact exp_log xp
  apply payment
  intro k hk
  let P : ℕ := 2^k.1
  let D0 : ℕ := 2^k.2
  let price : ℝ := 0.063*(r/2 * highPrimeEta (h*log 2) * (D r k+V h r k))
  have ppos : 0 < P := by dsimp [P]; positivity
  have dpos : 0 < D0 := by dsimp [D0]; positivity
  have cap : 4*P*D0 ≤ A := by
    apply PrefixRectangle.moduli_below_center xp height' ppos dpos _ center
    dsimp only [P,D0]
    push_cast
    rw [log_pow, log_pow]
    change _ ≤ (11/20:ℝ)*logReference n
    rw [heightEq, ← add_mul, ← mul_assoc]
    convert mul_le_mul_of_nonneg_right (degree k hk) (log_nonneg (by norm_num : (1:ℝ) ≤ 2)) using 1 <;> ring_nf
  have jcard : (J k).card ≤ D0 := by
    have bound := card_le_card (show J k ⊆ Ico D0 (2*D0) from
      fun d hd => mem_Ico.mpr ⟨(short k hk d hd).1,(short k hk d hd).2.1⟩)
    simpa only [Nat.card_Ico,show 2*D0-D0=D0 by omega] using bound
  have fits (p : ℕ) (hp : p∈I k) (d : ℕ) (hd : d∈J k) :
      0 < p*d ∧ Odd (p*d) ∧ p*d≤A := by
    obtain ⟨pl,pu⟩ := mem_Ico.mp (long k hk hp)
    obtain ⟨dl,du,odd⟩ := short k hk d hd
    refine ⟨Nat.mul_pos (ppos.trans_le pl) (dpos.trans_le dl), (longOdd k hk p hp).mul odd, ?_⟩
    exact (Nat.mul_le_mul pu.le du.le).trans (by
      calc
        (2*P)*(2*D0) = 4*P*D0 := by ring
        _ ≤ A := cap)
  have atShift (s : ℕ) :
      |scoreBox (B-A) A L (I k) (J k) sign rankAt s| ≤ price := by
    have estimate := box_bound_4455 theta height' (X:=X/2) (by positivity) wide ppos dpos
      (I k) (J k) sign rankAt s (long k hk) (short k hk) (marks k hk) jcard
      (signNorm k hk) fits (by simpa [X] using start) (by simpa [X] using stop)
    refine estimate.trans_eq ?_
    unfold price D V
    dsimp only [P,D0,M,dyad,L]
    push_cast
    rw [scale, ← heightEq]
    ring
  have Wpos : 0 < shiftWidth L := by simp [shiftWidth]
  change |triangularMean (shiftWidth L) (scoreBox (B-A) A L (I k) (J k) sign rankAt)| ≤ price
  apply abs_le.mpr
  constructor
  · rw [← mean_const Wpos (-price)]
    exact mean_mono fun u _ v _ => (abs_le.mp (atShift (u+v))).1
  · rw [← mean_const Wpos price]
    exact mean_mono fun u _ v _ => (abs_le.mp (atShift (u+v))).2

/-- A finite family of occupied boxes in long-short coordinates. The
ordinary divisor is kept intact in every box. -/
theorem on_ray_1500 {n A B : ℕ} {h : ℝ}
    (theta : LegendreP2.DyadicPrimeMass.Theta4) (hn : 2 ≤ n)
    (ha : n^2 ≤ A) (hab : A ≤ B) (hb : B ≤ n^2+2*n) (wide : 2 ≤ B-A)
    (height : 1500 ≤ h) (heightEq : logReference n = h*log 2)
    (radius : 0.4851*(2:ℝ)^(h/2) ≤ (halfRadius (B-A):ℝ))
    {V0 : ℝ} (volume : 0.56/(0.124*(h*log 2)) ≤ V0)
    (T : Finset (ℕ×ℕ)) (I J : ℕ×ℕ → Finset ℕ)
    (sign : ℕ → ℝ) (rankAt : ℕ → ℕ)
    (long : ∀ k∈T, I k ⊆ Ico (2^k.1) (2*2^k.1))
    (longOdd : ∀ k∈T, ∀ p∈I k, Odd p)
    (short : ∀ k∈T, ∀ d∈J k, 2^k.2 ≤ d ∧ d < 2*2^k.2 ∧ Odd d)
    (marks : ∀ k∈T, ∀ p∈I k,
      p ∈ markedPrimes (logReference n) ∧ exp (0.4455*logReference n) ≤ (p:ℝ))
    (signNorm : ∀ k∈T, ∀ d∈J k, |sign d| ≤ 1)
    (degree : ∀ k∈T, (k.1:ℝ)+k.2 ≤ 0.55*h)
    (shortDegree : ∀ k∈T, (k.2:ℝ) ≤ 0.075*h)
    (weightedDegree : ∀ k∈T, 2*(k.1:ℝ)+k.2 ≤ 2*(14/29)*h) :
    (∑ k∈T, |triangularMean (shiftWidth (logReference n)) (fun s =>
      scoreBox (B-A) A (logReference n) (I k) (J k) sign rankAt s)|) ≤
      0.00025 * ((halfRadius (B-A):ℝ)*V0) := by
  have Lmin : 1000 ≤ logReference n := by
    rw [heightEq]
    linarith only [(height_log_at_1500 height).1]
  exact on_ray_4455 theta hn ha hab hb wide Lmin heightEq T I J sign rankAt long
    longOdd short marks signNorm degree
    (fun S => high_payment_1500 T S height radius volume degree shortDegree weightedDegree)

/-- Full high-mark price wherever the score main term applies. -/
theorem on_ray_at_1000 {n A B : ℕ} {h : ℝ}
    (theta : LegendreP2.DyadicPrimeMass.Theta4) (hn : 2 ≤ n)
    (ha : n^2 ≤ A) (hab : A ≤ B) (hb : B ≤ n^2+2*n) (wide : 2 ≤ B-A)
    (Lmin : 1000 ≤ logReference n) (heightEq : logReference n = h*log 2)
    (radius : 0.4851*(2:ℝ)^(h/2) ≤ (halfRadius (B-A):ℝ))
    {V0 : ℝ} (volume : 0.56/(0.124*(h*log 2)) ≤ V0)
    (T : Finset (ℕ×ℕ)) (I J : ℕ×ℕ → Finset ℕ)
    (sign : ℕ → ℝ) (rankAt : ℕ → ℕ)
    (long : ∀ k∈T, I k ⊆ Ico (2^k.1) (2*2^k.1))
    (longOdd : ∀ k∈T, ∀ p∈I k, Odd p)
    (short : ∀ k∈T, ∀ d∈J k, 2^k.2 ≤ d ∧ d < 2*2^k.2 ∧ Odd d)
    (marks : ∀ k∈T, ∀ p∈I k,
      p ∈ markedPrimes (logReference n) ∧ exp (0.4455*logReference n) ≤ (p:ℝ))
    (signNorm : ∀ k∈T, ∀ d∈J k, |sign d| ≤ 1)
    (degree : ∀ k∈T, (k.1:ℝ)+k.2 ≤ 0.55*h)
    (shortDegree : ∀ k∈T, (k.2:ℝ) ≤ 0.075*h)
    (weightedDegree : ∀ k∈T, 2*(k.1:ℝ)+k.2 ≤ 2*(14/29)*h) :
    (∑ k∈T, |triangularMean (shiftWidth (logReference n)) (fun s =>
      scoreBox (B-A) A (logReference n) (I k) (J k) sign rankAt s)|) ≤
      0.0005 * ((halfRadius (B-A):ℝ)*V0) := by
  have low : 1000 ≤ h*log 2 := heightEq ▸ Lmin
  have height : 1442 ≤ h := by
    by_contra! insufficient
    have hlog := mul_lt_mul_of_pos_right insufficient (log_pos (by norm_num : (1:ℝ)<2))
    linarith only [low,hlog,log_two_lt_d9]
  exact on_ray_4455 theta hn ha hab hb wide Lmin heightEq T I J sign rankAt long
    longOdd short marks signNorm degree
    (fun S => high_payment_1442 T S height low radius volume degree shortDegree weightedDegree)

#print axioms on_ray
#print axioms on_ray_1500
#print axioms on_ray_at_1000

#print axioms high_payment

end
end OppermannP2.MonotoneHighMarkRayAudit
