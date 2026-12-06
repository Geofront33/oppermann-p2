import OppermannP2.Analytic.HeadTail.PrefixPureKernelAudit
import OppermannP2.Analytic.HeadTail.PrefixPureRayAudit
import OppermannP2.Analytic.HeadTail.PrefixCrossedConstantsAudit

namespace OppermannP2.PrefixPureRay
open Real Finset
open PrefixPurePrice PrefixCrossedConstantsAudit

noncomputable section

private def dyad (t : ℝ) : ℝ := (2:ℝ)^t
private def M (i : ℕ) : ℝ := (2:ℝ)^i

private theorem dpos (t : ℝ) : 0 < dyad t := by unfold dyad; positivity
private theorem dmono {a b : ℝ} (h : a ≤ b) : dyad a ≤ dyad b := rpow_le_rpow_of_exponent_le (by norm_num) h
private theorem dadd (a b : ℝ) : dyad (a+b)=dyad a*dyad b := rpow_add (by norm_num) _ _
private theorem dneg (a : ℝ) : dyad (-a)=(dyad a)⁻¹ := rpow_neg (by norm_num) _
private theorem dmul (a b : ℝ) : dyad a ^ b = dyad (a*b) := (rpow_mul (by norm_num) _ _).symm
private theorem mdyad (i : ℕ) : M i=dyad (i:ℝ) := (rpow_natCast _ _).symm
private theorem mpos (i : ℕ) : 0 < M i := by rw [mdyad]; exact dpos _
private theorem mprod (i j : ℕ) (a b : ℝ) :
    M i ^ a * M j ^ b = dyad (a*(i:ℝ)+b*(j:ℝ)) := by
  rw [mdyad,mdyad,dmul,dmul,←dadd]
  congr 1
  ring

private theorem combine_mono {a b c d : ℝ} (ac : a ≤ b) (cd : c ≤ d) :
    dyad a*dyad c ≤ dyad (b+d) := by rw [←dadd]; apply dmono; linarith only [ac,cd]

private theorem upper_inverse_rpow {c r h s : ℝ}
    (rad : (0.4851:ℝ)*dyad (h/2) ≤ r) (s0 : 0 ≤ s)
    (cc : ((0.4851:ℝ)^s)⁻¹ ≤ c) :
    (r^s)⁻¹ ≤ c*dyad (-s*h/2) := by
  have rp : 0 < r := (mul_pos (by norm_num) (dpos _)).trans_le rad
  have rr : 0 < (0.4851:ℝ)*dyad (h/2) := mul_pos (by norm_num) (dpos _)
  have order := rpow_le_rpow rr.le rad s0
  have inv := inv_anti₀ (rpow_pos_of_pos rr _) order
  rw [mul_rpow (by norm_num) (dpos _).le,dmul,mul_inv_rev,←dneg,
    show -(h/2*s) = -s*h/2 by ring,mul_comm] at inv
  exact inv.trans (mul_le_mul_of_nonneg_right cc (dpos _).le)

private theorem fourth_pos {h : ℝ} :
    (dyad h/2)^(1/4:ℝ) = dyad (h/4)*dyad (-(1/4)) := by
  rw [div_rpow (dpos _).le (by norm_num),dmul,div_eq_mul_inv]
  change dyad (h*(1/4))* (dyad (1/4))⁻¹ = _
  rw [←dneg,show h*(1/4)=h/4 by ring]

private theorem strength_pos {h : ℝ} : (dyad h/2)^(1/4:ℝ) ≤ dyad (h/4) := by
  rw [fourth_pos]
  have upper : dyad (-(1/4)) ≤ 1 := by simpa only [dyad,rpow_zero] using
      (dmono (show -(1/4:ℝ) ≤ 0 by norm_num))
  exact mul_le_of_le_one_right (dpos _).le upper

private theorem strength_inv {h : ℝ} :
    ((dyad h/2)^(1/4:ℝ))⁻¹ ≤ 2*dyad (-h/4) := by
  rw [fourth_pos,mul_inv_rev,←dneg,←dneg,neg_neg,show -(h/4)=-h/4 by ring]
  have fee : dyad (1/4) ≤ 2 := by simpa only [dyad,rpow_one] using
    (dmono (show (1/4:ℝ) ≤ 1 by norm_num))
  exact mul_le_mul_of_nonneg_right fee (dpos _).le

private theorem coefficient_root (x : ℝ) (xx : x ≤ 64) : sqrt x ≤ 8 :=
  (sqrt_le_iff).2 ⟨by norm_num, by norm_num; exact xx⟩

private theorem small_pos {h r : ℝ} (height : 1821 ≤ h) (rad : (0.4851:ℝ)*dyad (h/2) ≤ r)
    (i j : ℕ) (degree : (i:ℝ)+j ≤ 0.55*h) (short : (j:ℝ) ≤ 0.0875*h) :
    34*sqrt (32*sqrt 2)*(dyad h/2)^(1/4:ℝ)*M i^(1/2:ℝ)*M j/r^(5/4:ℝ) ≤ 1360*dyad (-0.040625*h) := by
  have hp : 0 ≤ h := by linarith only [height]
  have cr : sqrt (32*sqrt (2:ℝ)) ≤ 8 := coefficient_root _ (by
    have s : sqrt (2:ℝ) ≤ 2 := (sqrt_le_iff).2 (by norm_num)
    linarith only [s])
  have cap : ((0.4851:ℝ)^(5/4:ℝ))⁻¹ ≤ 5 := by
    have rpow : (0.4851:ℝ)^2 ≤ (0.4851:ℝ)^(5/4:ℝ) := by
      rw [←rpow_natCast]
      exact rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
    exact (inv_anti₀ (by norm_num) rpow).trans (by norm_num)
  have rr := upper_inverse_rpow rad (s:=5/4) (by norm_num) cap
  have row : M i ^ (1/2:ℝ)*M j ≤ dyad (0.31875*h) := by
    rw [←rpow_one (M j),mprod]
    exact dmono (by linarith only [degree,short])
  have paired := mul_le_mul (strength_pos (h:=h)) row (mul_nonneg (rpow_nonneg (mpos _).le _) (mpos _).le) (dpos _).le
  have rp : 0 < r := (mul_pos (by norm_num) (dpos _)).trans_le rad
  have joined := mul_le_mul paired rr (by positivity) (mul_nonneg (dpos _).le (dpos _).le)
  calc
    _ = (34*sqrt (32*sqrt 2))*(((dyad h/2)^(1/4:ℝ)*(M i^(1/2:ℝ)*M j))*(r^(5/4:ℝ))⁻¹) := by ring
    _ ≤ (34*8)*((dyad (h/4)*dyad (0.31875*h))*(5*dyad (-(5/4:ℝ)*h/2))) :=
      mul_le_mul (mul_le_mul_of_nonneg_left cr (by norm_num)) joined (by unfold dyad M; positivity) (by norm_num)
    _ = 1360*dyad (-0.05625*h) := by
      rw [←dadd]
      calc
        _ = 1360*(dyad (h/4+0.31875*h)*dyad (-(5/4:ℝ)*h/2)) := by ring
        _ = _ := by rw [←dadd]; congr 2; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (dmono (by linarith only [hp] :
      -0.05625*h ≤ -0.040625*h)) (by norm_num)

private theorem small_inv {h r : ℝ} (rad : (0.4851:ℝ)*dyad (h/2) ≤ r)
    (i j : ℕ) (degree : (i:ℝ)+j ≤ 0.55*h) (short : (j:ℝ) ≤ 0.0875*h) :
    26*sqrt (16*sqrt 8)*M i^(5/4:ℝ)*M j^(3/2:ℝ)/(r*(dyad h/2)^(1/4:ℝ)) ≤ 1248*dyad (-0.040625*h) := by
  have cr : sqrt (16*sqrt (8:ℝ)) ≤ 8 := coefficient_root _ (by
    have s : sqrt (8:ℝ) ≤ 4 := (sqrt_le_iff).2 (by norm_num)
    linarith only [s])
  have rr := upper_inverse_rpow rad (s:=1) (c:=3) (by norm_num) (by norm_num [rpow_one])
  rw [rpow_one,neg_one_mul] at rr
  have row : M i ^ (5/4:ℝ)*M j^(3/2:ℝ) ≤ dyad (0.709375*h) := by
    rw [mprod]
    exact dmono (by linarith only [degree,short])
  have rp : 0 < r := (mul_pos (by norm_num) (dpos _)).trans_le rad
  have paired := mul_le_mul row rr (inv_nonneg.mpr rp.le) (dpos _).le
  have joined := mul_le_mul paired (strength_inv (h:=h)) (by unfold dyad; positivity) (mul_nonneg (dpos _).le (mul_nonneg (by norm_num) (dpos _).le))
  calc
    _ = (26*sqrt (16*sqrt 8))*(((M i^(5/4:ℝ)*M j^(3/2:ℝ))*r⁻¹)*
        ((dyad h/2)^(1/4:ℝ))⁻¹) := by ring
    _ ≤ (26*8)*((dyad (0.709375*h)*(3*dyad (-h/2)))*(2*dyad (-h/4))) :=
      mul_le_mul (mul_le_mul_of_nonneg_left cr (by norm_num)) joined (by unfold dyad M; positivity) (by norm_num)
    _ = _ := by
      calc
        _ = 1248*(dyad (0.709375*h)*dyad (-h/2)*dyad (-h/4)) := by ring
        _ = _ := by rw [←dadd,←dadd]; congr 2; ring

def D (r : ℝ) (k : ℕ×ℕ) : ℝ :=
  10.05*sqrt (2*(4+log (M k.2)/2))*M k.1*sqrt (M k.2)/r

def V (h r : ℝ) (k : ℕ×ℕ) : ℝ :=
  26*sqrt (16*sqrt 8)*M k.1^(5/4:ℝ)*M k.2^(3/2:ℝ)/(r*(dyad h/2)^(1/4:ℝ)) +
  34*sqrt (32*sqrt 2)*(dyad h/2)^(1/4:ℝ)*M k.1^(1/2:ℝ)*M k.2/r^(5/4:ℝ)

private theorem diameter_cap (T : Finset (ℕ×ℕ)) {h : ℝ} (h0 : 0 ≤ h)
    (deg : ∀ k∈T,(k.1:ℝ)+(k.2:ℝ) ≤ 0.55*h) :
    (T.card:ℝ) ≤ (h+1)^2 := by
  let R := range (⌊h⌋₊+1)
  have subset : T⊆R×ˢR := by
    intro k hk
    have d := deg k hk
    have cap : 0.55*h ≤ h := by linarith only [h0]
    have first : (k.1:ℝ) ≤ h := by linarith only [d,cap,(Nat.cast_nonneg k.2 : (0:ℝ) ≤ k.2)]
    have second : (k.2:ℝ) ≤ h := by linarith only [d,cap,(Nat.cast_nonneg k.1 : (0:ℝ) ≤ k.1)]
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor first)),
      mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor second))⟩
  have raw : (T.card:ℝ) ≤ ((R×ˢR).card:ℝ) := by exact_mod_cast card_le_card subset
  have bound : (R.card:ℝ) ≤ h+1 := by
    simp only [R,card_range,Nat.cast_add,Nat.cast_one]
    exact add_le_add (Nat.floor_le h0) le_rfl
  rw [card_product,Nat.cast_mul] at raw
  rw [pow_two]
  exact raw.trans (mul_le_mul bound bound (by positivity) (by positivity))

theorem geometric_price_sum (T : Finset (ℕ×ℕ)) {h r : ℝ} (height : 1821 ≤ h)
    (rad : (0.4851:ℝ)*dyad (h/2) ≤ r)
    (degree : ∀ k∈T,(k.1:ℝ)+k.2 ≤ 0.55*h) (short : ∀ k∈T,(k.2:ℝ) ≤ 0.0875*h)
    (marked : ∀ k∈T,2*(k.1:ℝ)+k.2 ≤ 2*(14/29)*h) :
    (∑ k∈T,(D r k+V h r k)) ≤ 2*((10.05*10.9/0.4851)*(h/1821)*(0.0875*h+1)*dyad (-(1/58:ℝ)*h)+
        1400*(h+1)^2*dyad (-0.040625*h)) := by
  have h0 : 0 ≤ h := by linarith only [height]
  have rp : 0 < r := (mul_pos (by norm_num) (dpos _)).trans_le rad
  have D_mark :
      (∑ k∈T,D r k) ≤ 2*((10.05*10.9/0.4851)*(h/1821)*(0.0875*h+1)*dyad (-(1/58:ℝ)*h)) := by
    have p (k) (hk : k∈T) :
        D r k ≤ (10.05*10.9*(h/1821)/r)*dyad ((k.1:ℝ)+(k.2:ℝ)/2) := by
      have cap := gcd_log_cap height (height_log_window height).2
        (v:=log (M k.2)) (by
          rw [show log (M k.2)=(k.2:ℝ)*log 2 by exact log_pow 2 k.2]
          have z := mul_le_mul_of_nonneg_right (short k hk) (log_nonneg (by norm_num : (1:ℝ) ≤ 2))
          convert z using 1; ring)
      have pow : M k.1*sqrt (M k.2)=dyad ((k.1:ℝ)+(k.2:ℝ)/2) := by
        rw [sqrt_eq_rpow,←rpow_one (M k.1),mprod]
        congr 1
        ring
      unfold D
      calc
        _ = (10.05*sqrt (2*(4+log (M k.2)/2))/r) * (M k.1*sqrt (M k.2)) := by ring
        _ ≤ _ := by
          rw [pow]
          simpa only [mul_assoc] using (mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left cap (show (0:ℝ) ≤ 10.05 by norm_num)) rp.le) (dpos _).le)
    have geom := marked_degree_moment T (U:=0.0875*h) (B:=(14/29)*h)
      (by positivity) (fun k hk => by linarith only [marked k hk]) short
    have ratio : dyad ((14/29)*h)/r ≤ dyad (-(1/58:ℝ)*h)/0.4851 := by
      refine (div_le_div_of_nonneg_left (dpos _).le (mul_pos (by norm_num) (dpos _)) rad).trans_eq ?_
      rw [div_eq_mul_inv,mul_inv_rev,←dneg,←mul_assoc,←dadd,div_eq_mul_inv]
      congr 2
      ring
    calc
      _ ≤ ∑ k∈T,(10.05*10.9*(h/1821)/r)*dyad ((k.1:ℝ)+(k.2:ℝ)/2) := sum_le_sum p
      _ = (10.05*10.9*(h/1821)/r)*∑ k∈T,dyad ((k.1:ℝ)+(k.2:ℝ)/2) := by rw [mul_sum]
      _ ≤ (10.05*10.9*(h/1821)/r)*(2*(0.0875*h+1)*dyad ((14/29)*h)) :=
        mul_le_mul_of_nonneg_left geom (by positivity)
      _ = (10.05*10.9*(h/1821)*2*(0.0875*h+1))*(dyad ((14/29)*h)/r) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left ratio (by positivity)).trans_eq (by ring)
  have nonzero :
      (∑ k∈T,V h r k) ≤ 2*(1400*(h+1)^2*dyad (-0.040625*h)) := by
    calc
      _ ≤ ∑ _ ∈T,(1248+1360)*dyad (-0.040625*h) := by
        apply sum_le_sum
        intro k hk
        exact (add_le_add (small_inv rad _ _ (degree k hk) (short k hk))
          (small_pos height rad _ _ (degree k hk) (short k hk))).trans_eq (by ring)
      _ = (T.card:ℝ)*((1248+1360)*dyad (-0.040625*h)) := by simp
      _ ≤ (h+1)^2*((1248+1360)*dyad (-0.040625*h)) :=
        mul_le_mul_of_nonneg_right (diameter_cap T h0 degree) (mul_nonneg (by norm_num) (dpos _).le)
      _ ≤ _ := by
        have sc := mul_nonneg (sq_nonneg (h+1)) (dpos (-0.040625*h)).le
        nlinarith only [sc]
  rw [sum_add_distrib]
  exact (add_le_add D_mark nonzero).trans_eq (by ring)

#print axioms geometric_price_sum

end
end OppermannP2.PrefixPureRay
