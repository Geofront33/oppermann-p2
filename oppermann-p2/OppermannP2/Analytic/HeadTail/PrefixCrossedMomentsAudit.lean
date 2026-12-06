import OppermannP2.Analytic.HeadTail.ScoreSievePrefixPhysicalMomentsExperiment
import OppermannP2.Analytic.HeadTail.ScoreSievePrefixPointwiseMomentsExperiment

/-! Geometric moments for crossed boxes with no common divisor. The
physical height is a real parameter and only the axis indices are integral. -/

namespace OppermannP2.PrefixCrossedMomentsAudit

open Finset Real
open ScoreSievePrefixPhysicalMomentsExperiment
open LegendreP2.DyadicPrimeMass (Theta4)

noncomputable section

abbrev degreeBound : ℝ := 0.55
abbrev lowerShort : ℝ := 0.08745
abbrev upperShort : ℝ := 0.175
abbrev lowerRadius : ℝ := 0.4851

def dyad (s : ℝ) : ℝ := (2:ℝ)^s

def G (s : ℝ) : ℝ := (1-dyad (-s))⁻¹

private theorem dyad_pos (s : ℝ) : 0 < dyad s := by unfold dyad; positivity

private theorem dyad_add (a b : ℝ) : dyad (a+b)=dyad a*dyad b :=
  rpow_add (by norm_num) _ _

private theorem pow_dyad (a : ℝ) (j : ℕ) : dyad a^j=dyad (a*j) := by
  unfold dyad
  rw [rpow_mul (by norm_num : (0:ℝ)≤2),rpow_natCast]

private theorem G_pos {s : ℝ} (sp : 0 < s) : 0 < G s := by
  unfold G dyad
  apply inv_pos.mpr
  apply sub_pos.mpr
  have ex := rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2) (show -s<0 by linarith only [sp])
  simpa using ex

private theorem dyad_order {a b : ℝ} (h : a ≤ b) : dyad a ≤ dyad b :=
  rpow_le_rpow_of_exponent_le (by norm_num) h

private theorem dyad_inv (a : ℝ) : (dyad a)⁻¹=dyad (-a) := by
  unfold dyad
  rw [rpow_neg (by norm_num : 0 ≤ (2:ℝ))]

/-- The area and the short-axis cap control every occupied subset of a
finite dyadic grid, with two independent geometric moment rates. -/
theorem dyadic_mixed_physical (T : Finset (ℕ×ℕ)) {d u a b : ℝ} (d0 : 0 ≤ d) (u0 : 0 ≤ u)
    (ap : 0 < a) (bp : 0 < b)
    (deg : ∀ k∈T, ((k.1+k.2:ℕ):ℝ) ≤ d) (hi : ∀ k∈T, (k.2:ℝ) ≤ u) :
    (∑ k∈T, dyad (a*(k.1:ℝ)+(a+b)*(k.2:ℝ))) ≤ dyad (a*d+b*u)*G a*G b := by
  let D := ⌊d⌋₊
  let U := ⌊u⌋₊
  have dBound : (D:ℝ) ≤ d := Nat.floor_le d0
  have uBound : (U:ℝ) ≤ u := Nat.floor_le u0
  have ba : 1 < dyad a := by
    unfold dyad
    simpa using (rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2) ap)
  have bb : 1 < dyad b := by
    unfold dyad
    simpa using (rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2) bp)
  have moment := ScoreSievePrefixPointwiseMomentsExperiment.weighted_moment T (fun _ => 1)
    (D:=D) (U:=U) ba bb (a:=0) (b:=1) (by norm_num) (by norm_num)
    (fun k hk => Nat.le_floor (deg k hk)) (fun k hk => Nat.le_floor (hi k hk))
    (fun k hk => by simp)
  simp only [one_mul,zero_mul,zero_div,zero_add] at moment
  simp_rw [pow_dyad,←dyad_add,Nat.cast_add] at moment
  have ex (k : ℕ×ℕ) : a*((k.1:ℝ)+k.2)+b*k.2 = a*k.1+(a+b)*k.2 := by ring
  simp_rw [ex] at moment
  refine moment.trans ?_
  rw [dyad_inv a,dyad_inv b]
  calc
    _ = dyad (a*(D:ℝ)+b*U)*G a*G b := by unfold G; simp only [div_eq_mul_inv]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (dyad_order (add_le_add (mul_le_mul_of_nonneg_left dBound ap.le)
        (mul_le_mul_of_nonneg_left uBound bp.le))) (G_pos ap).le) (G_pos bp).le

/-- For the diagonal, the lower short cutoff controls the coupled area
sum. This formulation keeps a full unit of rounding at the lower end. -/
theorem diagonal_physical_lower {h : ℝ} (height : 1821 ≤ h) (T : Finset (ℕ×ℕ))
    (deg : ∀ k∈T, ((k.1+k.2:ℕ):ℝ) ≤ degreeBound*h)
    (lo : ∀ k∈T, lowerShort*h-1 ≤ (k.2:ℝ)) :
    (∑ k∈T, base^k.1) ≤ dyad ((degreeBound-lowerShort)*h/2+1/2)*G (1/2)*G (1/2) := by
  by_cases em : T=∅
  · rw [em,sum_empty]
    exact mul_nonneg (mul_nonneg (dyad_pos _).le (G_pos (by norm_num)).le) (G_pos (by norm_num)).le
  obtain ⟨k,hk⟩ := nonempty_iff_ne_empty.mpr em
  have h0 : 0≤h := by linarith only [height]
  let D := ⌊degreeBound*h⌋₊
  let U := ⌈lowerShort*h-1⌉₊
  have Db : ∀ k∈T,k.1+k.2≤D := fun k hk=>Nat.le_floor (deg k hk)
  have Ub : ∀ k∈T,U≤k.2 := fun k hk=>Nat.ceil_le.mpr (lo k hk)
  have pair : U≤D := (Ub k hk).trans ((Nat.le_add_left _ _).trans (Db k hk))
  have d : (D:ℝ)≤degreeBound*h := Nat.floor_le (by positivity)
  have u : lowerShort*h-1≤(U:ℝ) := Nat.le_ceil _
  have ab : base=dyad (1/2) := by unfold base dyad; rw [sqrt_eq_rpow]
  have blt : 1 < base := by
    rw [ab]
    unfold dyad
    simpa using (rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2) (by norm_num : (0:ℝ)<1/2))
  have mom := ScoreSievePrefixBoxMomentsExperiment.diagonal_moment T blt Db Ub
  refine mom.trans ?_
  rw [ab,pow_dyad,dyad_inv]
  calc
    _ ≤ dyad ((degreeBound-lowerShort)*h/2+1/2)/((1-dyad (-(1/2)))*(1-dyad (-(1/2)))) := by
      apply div_le_div_of_nonneg_right _
        (mul_nonneg (inv_nonneg.mp (G_pos (by norm_num : (0:ℝ)<1/2)).le)
          (inv_nonneg.mp (G_pos (by norm_num : (0:ℝ)<1/2)).le))
      apply dyad_order
      rw [Nat.cast_sub pair]
      have aa := div_le_div_of_nonneg_right (sub_le_sub d u) (show (0:ℝ)≤2 by norm_num)
      convert aa using 1 <;> ring
    _ = _ := by unfold G; rw [←div_div]; simp only [div_eq_mul_inv]

/-- Rays for the three crossed moments before substituting the radius.
`shortMass` uses exactly the prime count from the previous density proof. -/
def shortMass (h : ℝ) : ℝ := slope h * G (1/2)^3 + endpointDebit h * G (1/2)^2 +
  dyad (-sigma*h/2)*G (1/2)^2

private theorem pos_moment {h : ℝ} (height : 1821 ≤ h) (T : Finset (ℕ×ℕ))
    (S : (ℕ×ℕ) → Finset ℕ) (theta : Theta4)
    (deg : ∀ k∈T, ((k.1+k.2:ℕ):ℝ) ≤ degreeBound*h)
    (hi : ∀ k∈T, (k.2:ℝ) ≤ upperShort*h)
    (subset : ∀ k∈T, S k ⊆ Ico (2^k.2) (2*(2^k.2)))
    (pair : ∀ k ∈ T, 0.157*h ≤ (k.2:ℝ) → ∃ p q : ℕ→ℕ, ∀ m∈S k,
      p m*q m=m ∧ (p m).Prime ∧ (q m).Prime ∧
        log (p m:ℝ) ≤ 0.0875*(h*log 2) ∧ log (q m:ℝ) ≤ 0.0875*(h*log 2)) :
    (∑ k∈T, shortDensity S k * base^(k.1+2*k.2)) ≤ dyad (0.3625*h)*shortMass h := by
  have old := positive_physical height T S theta
    (fun k hk=>Nat.le_floor (deg k hk))
    (fun k hk=>Nat.le_floor ((hi k hk).trans_eq (by unfold upperShort; norm_num [A]))) subset
    (fun k hk hh=>pair k hk (by convert hh using 1; norm_num [A,sigma]))
  refine old.trans_eq ?_
  have dre : ratio=dyad (-(1/2)) := by
    unfold ratio base
    rw [sqrt_eq_rpow]
    exact dyad_inv (1/2)
  have gap : 0 < 1-dyad (-(1/2)) := inv_pos.mp (G_pos (by norm_num : (0:ℝ)<1/2))
  have ex1 : (g+2*A)*h/2=0.3625*h := by norm_num [g,A]; ring
  have ex2 : (g+2*A-sigma)*h/2=0.3625*h+(-sigma*h/2) := by norm_num [g,A]; ring
  rw [dre,ex1,ex2]
  change dyad (0.3625*h)*((slope h*dyad (-(1/2))/(1-dyad (-(1/2)))^2+
    (slope h+endpointDebit h)/(1-dyad (-(1/2))))/(1-dyad (-(1/2))))+
    dyad (0.3625*h+(-sigma*h/2))/((1-dyad (-(1/2)))*(1-dyad (-(1/2)))) = _
  rw [dyad_add]
  unfold shortMass G
  field_simp [gap.ne']
  ring

open ScoreSievePrefixFourierKernelExperiment

/-- The unscaled price at the physical width `r`, with effective
odd-window radius `r/2` and long reciprocal budget `1/(4M)`. -/
def dyadicPrice (h r : ℝ) (S : (ℕ×ℕ)→Finset ℕ) (k : ℕ×ℕ) : ℝ :=
  uniformPrice (2^k.1) (2^k.2) (dyad (h-1)) ((0.5:ℝ)^2/(2:ℝ)^k.1)
    (shortDensity S k) ((2:ℝ)^k.1*2^k.2/r)

private theorem dyad_rpow (a b : ℝ) : (dyad a)^b=dyad (a*b) := by
  unfold dyad
  rw [rpow_mul (by norm_num : (0:ℝ)≤2)]

private theorem cast_axis (i : ℕ) : ((2^i:ℕ):ℝ)=dyad i := by
  unfold dyad
  rw [rpow_natCast]
  push_cast
  rfl

private theorem axis_dyad (i : ℕ) : (2:ℝ)^i=dyad i := (rpow_natCast _ _).symm

private theorem base_axis (i : ℕ) : base^i=dyad ((i:ℝ)/2) := by
  unfold base
  rw [sqrt_eq_rpow]
  change dyad (1/2)^i = _
  rw [pow_dyad]
  congr 1
  ring

private theorem density_one (S : (ℕ×ℕ)→Finset ℕ) (k : ℕ×ℕ)
    (subset : S k ⊆ Ico (2^k.2) (2*2^k.2)) : shortDensity S k≤1 := by
  have card := card_le_card subset
  rw [Nat.card_Ico,two_mul,Nat.add_sub_cancel] at card
  unfold shortDensity
  exact (div_le_one (by positivity)).mpr (by exact_mod_cast card)

def diagScalar (h r : ℝ) : ℝ := 3.135*sqrt (8+upperShort*h*log 2)/sqrt r *
  (dyad ((degreeBound-lowerShort)*h/2+1/2)*G (1/2)*G (1/2))

def posScalar (h r : ℝ) : ℝ := 12.3*sqrt (32*sqrt 2)*dyad ((h-1)/4)/r^(5/4:ℝ)*
  (dyad (0.3625*h)*shortMass h)

def invScalar (h r : ℝ) : ℝ := 7.6*sqrt (16*sqrt 8)/(r*dyad ((h-1)/4))*
  (dyad (0.73125*h)*G (5/4)*G (1/4))

/-- All crossed boxes in one scalar. Only the positive vdC term needs
the top short-axis prime density theorem. -/
theorem sum_uniform_prices {h r : ℝ} (height : 1821 ≤ h) (rp : 0<r) (T : Finset (ℕ×ℕ))
    (S : (ℕ×ℕ)→Finset ℕ) (theta : Theta4)
    (deg : ∀ k∈T, ((k.1+k.2:ℕ):ℝ) ≤ degreeBound*h)
    (lo : ∀ k∈T, lowerShort*h-1≤(k.2:ℝ)) (hi : ∀ k∈T,(k.2:ℝ)≤upperShort*h)
    (subset : ∀ k∈T, S k⊆Ico (2^k.2) (2*2^k.2))
    (pair : ∀ k∈T, 0.157*h≤(k.2:ℝ) → ∃ p q : ℕ→ℕ, ∀ m∈S k,
      p m*q m=m ∧ (p m).Prime ∧ (q m).Prime ∧
        log (p m:ℝ)≤0.0875*(h*log 2) ∧ log (q m:ℝ)≤0.0875*(h*log 2)) :
    (∑ k∈T,dyadicPrice h r S k) ≤ diagScalar h r+posScalar h r+invScalar h r := by
  let cD := 3.135*sqrt (8+upperShort*h*log 2)/sqrt r
  let cP := 12.3*sqrt (32*sqrt 2)*dyad ((h-1)/4)/r^(5/4:ℝ)
  let cU := 7.6*sqrt (16*sqrt 8)/(r*dyad ((h-1)/4))
  have cD0 : 0≤cD := by unfold cD; positivity
  have cP0 : 0≤cP := by unfold cP; positivity [dyad_pos ((h-1)/4)]
  have cU0 : 0≤cU := by unfold cU; positivity [dyad_pos ((h-1)/4)]
  have h0 : 0≤h := by linarith only [height]
  have lp : 0<log (2:ℝ) := log_pos (by norm_num)
  have point (k : ℕ×ℕ) (hk : k∈T) : dyadicPrice h r S k ≤ cD*base^k.1 +
      cP*(shortDensity S k*base^(k.1+2*k.2)) + cU*dyad ((5/4:ℝ)*k.1+1.5*k.2) := by
    have jcap : 8+(k.2:ℝ)*log 2≤8+upperShort*h*log 2 := by
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (hi k hk) lp.le)
    have den : 0 ≤ shortDensity S k := by unfold shortDensity; positivity
    have dB : 0≤dyad ((5/4:ℝ)*k.1+1.5*k.2) := (dyad_pos _).le
    have p1 : ((2:ℝ)^k.1)^(1/2:ℝ)*(2:ℝ)^k.2=base^(k.1+2*k.2) := by
      rw [base_axis,axis_dyad k.1,axis_dyad k.2,dyad_rpow,←dyad_add]
      congr 1
      push_cast
      ring
    have p2 : ((2:ℝ)^k.1)^(5/4:ℝ)*((2:ℝ)^k.2)^(3/2:ℝ)=dyad ((5/4:ℝ)*k.1+1.5*k.2) := by
      rw [axis_dyad k.1,axis_dyad k.2,dyad_rpow,dyad_rpow,←dyad_add]
      congr 1
      ring
    have sqr : sqrt ((2:ℝ)^k.1/r)=base^k.1/sqrt r := by
      rw [sqrt_div (by positivity),sqrt_eq_rpow,base_axis,←rpow_natCast]
      rw [show (2:ℝ)^(k.1:ℝ)=dyad k.1 by rfl,dyad_rpow]
      congr 2
      ring
    have lx : log ((2:ℝ)^k.2)=(k.2:ℝ)*log 2 := by rw [log_pow]
    have px := ScoreSievePrefixPointwiseMomentsExperiment.uniform_price_physical
      (M:=2^k.1) (N:=2^k.2) (eta:=0.5) (y:=r) (X:=dyad (h-1)) (rho:=shortDensity S k)
      (by positivity) (by positivity) (dyad_pos _) (by norm_num) rp
    unfold dyadicPrice
    push_cast at px
    rw [px,dyad_rpow,lx,sqr,
      show (h-1)*(1/4:ℝ)=(h-1)/4 by ring]
    rw [show (0.5:ℝ)*shortDensity S k*sqrt (32*sqrt 2)*dyad ((h-1)/4)*
          ((2:ℝ)^k.1)^(1/2:ℝ)*(2:ℝ)^k.2 =
        0.5*shortDensity S k*sqrt (32*sqrt 2)*dyad ((h-1)/4)*
          (((2:ℝ)^k.1)^(1/2:ℝ)*(2:ℝ)^k.2) by ring, p1,
      show (0.5:ℝ)*shortDensity S k*sqrt (16*sqrt 8)*
          ((2:ℝ)^k.1)^(5/4:ℝ)*((2:ℝ)^k.2)^(3/2:ℝ) =
        0.5*shortDensity S k*sqrt (16*sqrt 8)*
          (((2:ℝ)^k.1)^(5/4:ℝ)*((2:ℝ)^k.2)^(3/2:ℝ)) by ring, p2]
    rw [show 2*(4+(k.2:ℝ)*log 2/2)=8+(k.2:ℝ)*log 2 by ring]
    have dcap := sqrt_le_sqrt jcap
    have ucap := density_one S k (subset k hk)
    have dprice := mul_le_mul_of_nonneg_right dcap
      (show 0≤(3.135:ℝ)/sqrt r*base^k.1 by unfold base; positivity)
    have uprice := mul_le_mul_of_nonneg_right ucap (mul_nonneg cU0 dB)
    convert add_le_add (add_le_add dprice uprice)
      (le_refl (cP*(shortDensity S k*base^(k.1+2*k.2)))) using 1 <;> dsimp only [cD,cP,cU] <;> ring
  have Di := diagonal_physical_lower height T deg lo
  have Ps := pos_moment height T S theta deg hi subset pair
  have Us := dyadic_mixed_physical T (a:=5/4) (b:=1/4)
    (show 0≤degreeBound*h by positivity) (show 0≤upperShort*h by positivity)
    (by norm_num) (by norm_num) deg hi
  simp only [show (5:ℝ)/4+1/4=1.5 by norm_num,
    show ((5:ℝ)/4)*(degreeBound*h)+(1/4)*(upperShort*h)=0.73125*h by unfold degreeBound upperShort; ring] at Us
  calc
    _ ≤ ∑ k∈T,(cD*base^k.1+cP*(shortDensity S k*base^(k.1+2*k.2))+cU*dyad ((5/4:ℝ)*k.1+1.5*k.2)) :=
      sum_le_sum point
    _ ≤ _ := by
      simp only [sum_add_distrib,←mul_sum]
      unfold diagScalar posScalar invScalar
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left Di cD0) (mul_le_mul_of_nonneg_left Ps cP0))
        (mul_le_mul_of_nonneg_left Us cU0)

#print axioms dyadic_mixed_physical
#print axioms diagonal_physical_lower
#print axioms pos_moment
#print axioms sum_uniform_prices

end
end OppermannP2.PrefixCrossedMomentsAudit
