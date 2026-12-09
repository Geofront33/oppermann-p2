import OccupiedWindowDensity
import OppermannP2.Analytic.HeadTail.HeadTailLowScalarAudit
import OppermannP2.Analytic.HeadTail.HeadTailWindowJensenAudit
import OppermannP2.Analytic.ScoreSieveDyadicBudgetWheel

/-! Finite nonidentity fold sums for the low-mark tail branch. Small
folds retain both compulsory primes. The other folds use one integral
tail starting at the common strip edge. -/
namespace OppermannP2.ShiftedFoldMoments

open Finset Real TentTailCount ScoreSieveCoprime
open ScoreSievePhysicalAxes (ordinarySet)
open EulerScoreLaw (law delta)
open OccupiedSupport (gap boxes shortAxis gap_eq)
open TailHeight (height2)
open OccupiedWindowDensity (lower_for_moments)
open HeadTailWindowMoment
open HeadTailPairDensity (primeBand mem_primeBand)
open HeadTailWindowBand (inclusiveMass mass_le_inclusive)
open ScoreSieveDyadicBudget (gross inversePower_tail)
open PrefixCrossedMomentsAudit (dyad G)
open private dyad_pos G_pos from OppermannP2.Analytic.HeadTail.PrefixCrossedMomentsAudit
open private geometric_from_top from OppermannP2.Analytic.HeadTail.HeadTailDiagonalAudit
open private window_nonneg inverse_rpow_bound from OppermannP2.Analytic.HeadTail.HeadTailLowScalarAudit
open LegendreP2.DyadicPrimeMass (Theta4)
open LegendreP2.FullScore (Cell)
open scoped Classical

noncomputable section

private theorem box_bounds {n s : ℕ} {terminal : ℕ → ℤ} {k : Cell}
    (_xp : 0 < reference n) (height : 112 ≤ logReference n)
    (choices : ∀ p∈ordinarySet (reference n),∃ w>0,(terminal p,w)∈law p)
    (hit : k ∈ boxes n s terminal) :
    (k.1:ℝ) ≤ 0.4459*height2 n ∧ (k.2:ℝ) ≤ shortCap gap (height2 n) ∧
      (k.1:ℝ)+k.2 ≤ gross*height2 n := by
  obtain ⟨long,short,area⟩ := OccupiedBoxGeometry.box_bounds (le_trans (by norm_num) height) choices hit
  refine ⟨long,?_,?_⟩
  · rw [shortCap,gap_eq,show 3*(0.1041:ℝ)/2=0.15615 by norm_num]
    exact short
  · simpa only [show gross=(0.55:ℝ) by norm_num [gross]] using area

def foldedDensity (n : ℕ) (terminal : ℕ → ℤ) (e j : ℕ) : ℝ :=
  ((dividedAxis (shortAxis n 0 terminal j) e).card:ℝ)/quotientBase (2^j) e

theorem density_nonneg (n : ℕ) (terminal : ℕ → ℤ) (e j : ℕ) :
    0 ≤ foldedDensity n terminal e j := by unfold foldedDensity; positivity

theorem density_unit {n e : ℕ} {terminal : ℕ → ℤ} (j : ℕ)
    (_xp : 0 < reference n) (height : 112 ≤ logReference n)
    (choices : ∀ p∈ordinarySet (reference n),∃ w>0,(terminal p,w)∈law p)
    (ep : 0 < e) : foldedDensity n terminal e j ≤ 1 := by
  have qpos := quotientBase_pos (show 0 < (2:ℕ)^j by positivity) ep
  have bound := card_le_card (dividedAxis_box ep (OccupiedWindowDensity.short_axis_box (s:=0) j (le_trans (by norm_num) height) choices))
  rw [Nat.card_Ico,show 2*quotientBase (2^j) e-quotientBase (2^j) e=quotientBase (2^j) e by omega] at bound
  exact (div_le_one (Nat.cast_pos.mpr qpos)).mpr (by exact_mod_cast bound)

theorem density_near {n e j : ℕ} {terminal : ℕ → ℤ} {sigma : ℝ}
    (_xp : 0 < reference n) (height : 112 ≤ logReference n)
    (choices : ∀ p∈ordinarySet (reference n),∃ w>0,(terminal p,w)∈law p)
    (theta : Theta4) (ep : 0 < e) (sig : sigma ≤ 0.016)
    (cap : (j:ℝ) ≤ shortCap gap (height2 n))
    (near : shortCap gap (height2 n)-j ≤ sigma*height2 n)
    (small : (e:ℝ) < exp (lowerEdge gap sigma (height2 n) delta)) :
    let a := lowerEdge gap sigma (height2 n) delta
    foldedDensity n terminal e j ≤
      (windowLin a*(shortCap gap (height2 n)-j)+windowEps a delta)^2 := by
  let a := lowerEdge gap sigma (height2 n) delta
  let x := bandLow gap (height2 n) delta j
  let y := bandHigh gap (height2 n) j
  let P := primeBand x y
  have sigcap : sigma < 3*gap/2-31/250 := by rw [gap_eq]; linarith only [sig]
  have ap : 4 ≤ a := lower_for_moments height sig
  have log0 : 0 ≤ log (2:ℝ) := log_nonneg (by norm_num)
  have ax : a ≤ x := by
    have diff : (gap/2-sigma)*height2 n ≤ gap*height2 n/2-(shortCap gap (height2 n)-j) := by
      calc
        _ = gap*height2 n/2-sigma*height2 n := by ring
        _ ≤ _ := sub_le_sub_left near _
    exact sub_le_sub_right (mul_le_mul_of_nonneg_right diff log0) _
  have xy : x ≤ y := by
    have e : y-x = 2*log 2*(shortCap gap (height2 n)-j)+delta := by
      unfold x y bandLow bandHigh
      ring
    apply sub_nonneg.mp
    rw [e]
    exact add_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr cap)) (by norm_num [delta])
  have hP := mass_le_inclusive theta P (ap.trans ax) xy
    (fun _ hp => mem_primeBand.mp hp)
  have C := hP.trans (band_envelope j (by norm_num [delta]) cap near ap)
  have count := OccupiedWindowDensity.folded_short_axis_pairs (s:=0) (le_trans (by norm_num) height) choices sigcap near ep small
    (show shortAxis n 0 terminal j⊆shortAxis n 0 terminal j from Subset.rfl)
  dsimp only at count
  have sqMass := pow_le_pow_left₀ (show 0 ≤ HeadTailPairDensity.mass P from
    by unfold HeadTailPairDensity.mass; positivity) C 2
  let N := quotientBase (2^j) e
  have N0 : (0:ℝ) < N := Nat.cast_pos.mpr (quotientBase_pos (by positivity) ep)
  unfold foldedDensity
  change ((dividedAxis (shortAxis n 0 terminal j) e).card:ℝ)/(N:ℝ) ≤ _
  apply (div_le_iff₀ N0).mpr
  exact count.trans ((mul_le_mul_of_nonneg_left sqMass N0.le).trans_eq (by ring))

private theorem short_small {n e : ℕ} {terminal : ℕ → ℤ} (I : Finset ℕ)
    (xp : 0 < reference n) (height : 112 ≤ logReference n)
    (choices : ∀ p∈ordinarySet (reference n),∃ w>0,(terminal p,w)∈law p)
    (theta : Theta4) (ep : 0 < e) {t sigma : ℝ} (tp : 0 < t) (sig : sigma ≤ 0.016)
    (cap : ∀ j∈I,(j:ℝ) ≤ shortCap gap (height2 n))
    (small : (e:ℝ) < exp (lowerEdge gap sigma (height2 n) delta)) :
    (∑ j∈I,foldedDensity n terminal e j*dyad (-t*(shortCap gap (height2 n)-j))) ≤
      3*windowMoment t gap sigma (height2 n) delta := by
  let h := height2 n
  let a := lowerEdge gap sigma h delta
  let gamma := windowGamma gap sigma h
  let rho (j : ℕ) := foldedDensity n terminal e j
  have ap : 0 < a := (by norm_num : (0:ℝ) < 4).trans_le (lower_for_moments height sig)
  have half : (1/2:ℝ) ≤ gamma := by
    unfold gamma windowGamma
    linarith only [(dyad_pos ((3*sigma-gap/2)*h)).le]
  have lin0 : 0 ≤ windowLin a := by unfold windowLin; positivity
  have eps0 : 0 ≤ windowEps a delta := by unfold windowEps; positivity [show 0 ≤ delta by norm_num [delta]]
  have norm := window_split (rho:=fun j => rho j/2) I tp
    (show 0 ≤ gamma by linarith only [half]) lin0 eps0 cap
    (W:=sigma*h) (fun j _ => by
      have w := density_unit j xp height choices ep
      unfold rho
      linarith only [w])
    (fun j hj near => by
      have w := density_near xp height choices theta ep sig (cap j hj) near small
      apply (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
      let V := windowLin a*(shortCap gap h-j)+windowEps a delta
      change rho j ≤ V^2 at w
      change rho j ≤ (gamma*V^2)*2
      calc
        _ ≤ V^2 := w
        _ ≤ (2*gamma)*V^2 := by simpa only [one_mul] using
          mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ 2*gamma by linarith only [half]) (sq_nonneg V)
        _ = _ := by ring)
  have whole0 : 0 ≤ windowMoment t gap sigma h delta := by
    exact (sum_nonneg (fun j _ => mul_nonneg
      (div_nonneg (density_nonneg n terminal e j) (by norm_num)) (dyad_pos _).le)).trans norm
  have split : (∑ j∈I,rho j/2*dyad (-t*(shortCap gap h-j))) =
      (∑ j∈I,rho j*dyad (-t*(shortCap gap h-j)))/2 := by
    rw [sum_div]
    exact sum_congr rfl (fun j _ => by ring)
  rw [split] at norm
  change (∑ j∈I,rho j*dyad (-t*(shortCap gap h-j)))/2 ≤ windowMoment t gap sigma h delta at norm
  change (∑ j∈I,rho j*dyad (-t*(shortCap gap h-j))) ≤ 3*windowMoment t gap sigma h delta
  exact ((div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mp norm).trans
    (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (by norm_num) whole0)

private theorem short_large (I : Finset ℕ) {rho : ℕ → ℝ} {t B : ℝ} (tp : 0 < t)
    (cap : ∀ j∈I,(j:ℝ) ≤ B) (unit : ∀ j∈I,rho j ≤ 1) :
    (∑ j∈I,rho j*dyad (-t*(B-j))) ≤ G t := by
  calc
    _ ≤ ∑ j∈I,dyad (t*(j:ℝ)+(-t*B)) := by
      apply sum_le_sum
      intro j hj
      rw [show t*(j:ℝ)+(-t*B)=-t*(B-j) by ring]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (unit j hj) (dyad_pos _).le
    _ ≤ G t*dyad 0 := geometric_from_top I tp (fun j hj =>
      by nlinarith only [mul_nonneg tp.le (sub_nonneg.mpr (cap j hj))])
    _ = _ := by simp [dyad]

theorem folded_rectangle {n e : ℕ} {terminal : ℕ → ℤ} (T : Finset Cell)
    (xp : 0 < reference n) (height : 112 ≤ logReference n)
    (choices : ∀ p∈ordinarySet (reference n),∃ w>0,(terminal p,w)∈law p)
    (theta : Theta4) (ep : 0 < e) {a t sigma : ℝ} (apos : 0 < a) (tp : 0 < t)
    (sig : sigma ≤ 0.016) (included : T⊆boxes n 0 terminal)
    {rho : Cell → ℝ} (dom : ∀ k∈T,rho k ≤ foldedDensity n terminal e k.2) :
    (∑ k∈T,rho k*dyad (a*k.1+(a+t)*k.2)) ≤
      (dyad (a*(gross*height2 n)+t*shortCap gap (height2 n))*G a) *
        (if (e:ℝ) < exp (lowerEdge gap sigma (height2 n) delta)
          then 3*windowMoment t gap sigma (height2 n) delta else G t) := by
  apply mixed_from_short T apos
    (fun k hk => (box_bounds xp height choices (included hk)).2.2)
    dom (fun j _ => density_nonneg n terminal e j)
  have cap (j : ℕ) (hj : j∈T.image Prod.snd) : (j:ℝ) ≤ shortCap gap (height2 n) := by
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
    exact (box_bounds xp height choices (included hk)).2.1
  split
  · exact short_small _ xp height choices theta ep tp sig cap (by assumption)
  · exact short_large _ tp cap (fun j _ => density_unit j xp height choices ep)

/-- One real lower endpoint yields a finite inverse-power tail with no
rounding assumption on the strip edge. -/
theorem real_inverse_tail (E : Finset ℕ) {x s : ℝ} (x4 : 4 ≤ x) (hs : 1 < s)
    (large : ∀ e∈E,x ≤ (e:ℝ)) :
    (∑ e∈E,(e:ℝ)^(-s)) ≤ (x/2)^(1-s)/(s-1) := by
  let A := ⌊x⌋₊-1
  have floor2 : 2 ≤ ⌊x⌋₊ := Nat.le_floor (show (2:ℝ) ≤ x by linarith only [x4])
  have Ap : 0 < A := by unfold A; omega
  have ax : x/2 ≤ (A:ℝ) := by
    unfold A
    rw [Nat.cast_sub (by omega : 1 ≤ ⌊x⌋₊),Nat.cast_one]
    linarith only [x4,Nat.lt_floor_add_one x]
  have sep (e : ℕ) (he : e∈E) : A < e := by
    have bound : ⌊x⌋₊ ≤ e := Nat.floor_le_of_le (large e he)
    unfold A
    omega
  exact (inversePower_tail E Ap hs sep).trans
    (div_le_div_of_nonneg_right (rpow_le_rpow_of_nonpos
      (by linarith only [x4] : 0 < x/2) ax (by linarith only [hs])) (by linarith only [hs]))

private theorem exp4 {a : ℝ} (ap : 4 ≤ a) : 4 ≤ exp a := by
  linarith only [ap,add_one_le_exp a]

theorem positive_large_tail (E : Finset ℕ) {a : ℝ} (ap : 4 ≤ a)
    (large : ∀ e∈E,exp a ≤ (e:ℝ)) :
    (∑ e∈E,(e:ℝ)^(-(3/2):ℝ)) ≤ 3*exp (-a/2) := by
  have h := real_inverse_tail (s:=3/2) E (exp4 ap) (by norm_num) large
  refine h.trans ?_
  rw [show (1:ℝ)-3/2 = -(1/2) by norm_num,
    div_rpow (exp_pos _).le (by norm_num : (0:ℝ) ≤ 2),←exp_mul,
    rpow_neg (by norm_num : (0:ℝ) ≤ 2),←sqrt_eq_rpow]
  have sc : sqrt (2:ℝ) ≤ 3/2 := (sqrt_le_iff).mpr ⟨by norm_num,by norm_num⟩
  have s0 : sqrt (2:ℝ) ≠ 0 := (sqrt_pos.mpr (by norm_num)).ne'
  have read : a*(-(1/2))=-a/2 := by ring
  rw [read]
  calc
    _ = (2*sqrt 2)*exp (-a/2) := by field_simp [s0]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [sc]) (exp_pos _).le

theorem inverse_large_tail (E : Finset ℕ) {a : ℝ} (ap : 4 ≤ a)
    (large : ∀ e∈E,exp a ≤ (e:ℝ)) :
    (∑ e∈E,(e:ℝ)^(-(9/4):ℝ)) ≤ 2*exp (-(5/4:ℝ)*a) := by
  have h := real_inverse_tail (s:=9/4) E (exp4 ap) (by norm_num) large
  refine h.trans ?_
  rw [show (1:ℝ)-9/4 = -(5/4) by norm_num,
    div_rpow (exp_pos _).le (by norm_num : (0:ℝ) ≤ 2),←exp_mul,
    rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
  have sc : (2:ℝ)^(5/4:ℝ) ≤ 5/2 := by
    apply le_of_pow_le_pow_left₀ (n:=4) (by decide) (by norm_num)
    rw [←rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  have s0 : (2:ℝ)^(5/4:ℝ) ≠ 0 := (rpow_pos_of_pos (by norm_num) _).ne'
  rw [mul_comm a]
  calc
    _ = ((4/5)*(2:ℝ)^(5/4:ℝ))*exp (-(5/4:ℝ)*a) := by field_simp [s0]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [sc]) (exp_pos _).le

theorem low_fold_positive_mass (E : Finset ℕ) (wheel : ∀ e∈E,4001 ≤ e) :
    (∑ e∈E,(e:ℝ)^(-(3/2):ℝ)) ≤ 0.032 := by
  have h := inversePower_tail E (a:=4000) (s:=3/2) (by decide) (by norm_num)
    (fun e he => Nat.lt_of_succ_le (wheel e he))
  have norm : ((4000:ℝ)^((1:ℝ)-3/2))/(3/2-1)=2*(4000:ℝ)^(-1/2:ℝ) := by norm_num; ring
  exact (h.trans_eq norm).trans HeadTailLowScalar.folded_wheel_caps.1

theorem low_fold_inverse_mass (E : Finset ℕ) (wheel : ∀ e∈E,4001 ≤ e) :
    (∑ e∈E,(e:ℝ)^(-(9/4):ℝ)) ≤ 0.000026 := by
  have h := inversePower_tail E (a:=4000) (s:=9/4) (by decide) (by norm_num)
    (fun e he => Nat.lt_of_succ_le (wheel e he))
  have norm : ((4000:ℝ)^((1:ℝ)-9/4))/(9/4-1)=0.8*(4000:ℝ)^(-5/4:ℝ) := by norm_num; ring
  exact (h.trans_eq norm).trans HeadTailLowScalar.folded_wheel_caps.2

private theorem moment_nonneg {n : ℕ} {t sigma : ℝ} (tp : 0 < t) (height : 112 ≤ logReference n)
    (sig : sigma ≤ 0.016) : 0 ≤ windowMoment t gap sigma (height2 n) delta := by
  have ap := (by norm_num : (0:ℝ) < 4).trans_le (lower_for_moments height sig)
  have de : delta=(0.0005:ℝ) := by norm_num [delta]
  rw [gap_eq,de] at ap ⊢
  exact window_nonneg tp ap

/-- The two nonzero-frequency global fold sums differ only in the
power in their inverse-divisor tail. -/
theorem folded_rectangle_sum {n : ℕ} {terminal : ℕ → ℤ} (E : Finset ℕ) (T : ℕ → Finset Cell)
    (xp : 0 < reference n) (height : 112 ≤ logReference n)
    (choices : ∀ p∈ordinarySet (reference n),∃ w>0,(terminal p,w)∈law p)
    (theta : Theta4) (ep : ∀ e∈E,0 < e) {a t sigma s smallCap largeCap : ℝ}
    (apos : 0 < a) (tp : 0 < t) (sig : sigma ≤ 0.016)
    (included : ∀ e∈E,T e⊆boxes n 0 terminal)
    {rho : ℕ → Cell → ℝ} (dom : ∀ e∈E,∀ k∈T e,rho e k ≤ foldedDensity n terminal e k.2)
    (smallMass : (∑ e∈ E.filter (fun e : ℕ => (e:ℝ) < exp (lowerEdge gap sigma (height2 n) delta)),
      (e:ℝ)^(-s)) ≤ smallCap)
    (largeMass : (∑ e∈ E.filter (fun e : ℕ => ¬ (e:ℝ) < exp (lowerEdge gap sigma (height2 n) delta)),
      (e:ℝ)^(-s)) ≤ largeCap) :
    (∑ e∈E,(e:ℝ)^(-s)*∑ k∈T e,rho e k*dyad (a*k.1+(a+t)*k.2)) ≤
      (dyad (a*(gross*height2 n)+t*shortCap gap (height2 n))*G a) *
        (3*smallCap*windowMoment t gap sigma (height2 n) delta + G t*largeCap) := by
  let h := height2 n
  let W := windowMoment t gap sigma h delta
  let Q := dyad (a*(gross*h)+t*shortCap gap h)*G a
  let S := fun e : ℕ => (e:ℝ) < exp (lowerEdge gap sigma h delta)
  let F := fun e : ℕ => (e:ℝ)^(-s)
  have q0 : 0 ≤ Q := mul_nonneg (dyad_pos _).le (G_pos apos).le
  have w0 : 0 ≤ W := moment_nonneg tp height sig
  have g0 : 0 ≤ G t := (G_pos tp).le
  have body :
      (∑ e∈E,F e*∑ k∈T e,rho e k*dyad (a*k.1+(a+t)*k.2)) ≤
        ∑ e∈E,F e*(Q*(if S e then 3*W else G t)) := by
    exact sum_le_sum (fun e he => mul_le_mul_of_nonneg_left
      (folded_rectangle (T e) xp height choices theta (ep e he) apos tp sig
        (included e he) (dom e he)) (rpow_nonneg (Nat.cast_nonneg _) _))
  apply body.trans
  rw [←sum_filter_add_sum_filter_not E S]
  have smallEq : (∑ e∈E.filter S,F e*(Q*(if S e then 3*W else G t))) =
      (∑ e∈E.filter S,F e)*(Q*(3*W)) := by
    rw [sum_mul]
    exact sum_congr rfl (fun _ he => by rw [ite_eq_left (mem_filter.mp he).2])
  have largeEq : (∑ e∈E.filter (fun e => ¬S e),F e*(Q*(if S e then 3*W else G t))) =
      (∑ e∈E.filter (fun e => ¬S e),F e)*(Q*G t) := by
    rw [sum_mul]
    exact sum_congr rfl (fun _ he => by rw [ite_eq_right (mem_filter.mp he).2])
  rw [smallEq,largeEq]
  refine (add_le_add (mul_le_mul_of_nonneg_right smallMass (by positivity))
    (mul_le_mul_of_nonneg_right largeMass (mul_nonneg q0 g0))).trans_eq ?_
  ring

private theorem geometric_cap {t C : ℝ} (C0 : 0 < C)
    (estimate : dyad (-t) ≤ 1-1/C) : G t ≤ C := by
  have positive : 0 < 1-dyad (-t) := (one_div_pos.mpr C0).trans_le
    (by linarith only [estimate])
  unfold PrefixCrossedMomentsAudit.G
  rw [←one_div]
  apply (div_le_iff₀ positive).mpr
  have p := mul_le_mul_of_nonneg_left estimate C0.le
  rw [mul_sub, mul_one, mul_one_div_cancel C0.ne'] at p
  linarith only [p]

theorem G_half : G (1/2) ≤ 3.41422 := by
  apply geometric_cap (by norm_num)
  have v := inverse_rpow_bound (x:=2) (u:=1-1/(3.41422:ℝ)) (m:=1) (n:=2)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
  simpa only [dyad,neg_div,Nat.cast_ofNat,Nat.cast_one] using v

theorem G_quarter : G (1/4) ≤ 6.2853 := by
  apply geometric_cap (by norm_num)
  have v := inverse_rpow_bound (x:=2) (u:=1-1/(6.2853:ℝ)) (m:=1) (n:=4)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
  simpa only [dyad,neg_div,Nat.cast_ofNat,Nat.cast_one] using v

theorem G_five_quarters : G (5/4) ≤ 1.72548 := by
  apply geometric_cap (by norm_num)
  have v := inverse_rpow_bound (x:=2) (u:=1-1/(1.72548:ℝ)) (m:=5) (n:=4)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
  simpa only [dyad,neg_div,Nat.cast_ofNat,Nat.cast_one] using v

theorem G_three_halves : G (3/2) ≤ 1.54693 := by
  apply geometric_cap (by norm_num)
  have v := inverse_rpow_bound (x:=2) (u:=1-1/(1.54693:ℝ)) (m:=3) (n:=2)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
  simpa only [dyad,neg_div,Nat.cast_ofNat,Nat.cast_one] using v

private theorem folded_log_width : log (45/(0.4949:ℝ))/log 2 ≤ 6.6 := by
  have raw : (45/(0.4949:ℝ))^5 ≤ 2^33 := by norm_num
  have r := log_le_log (show 0 < (45/(0.4949:ℝ))^5 by positivity) raw
  rw [log_pow,log_pow] at r
  apply (div_le_iff₀ (log_pos (by norm_num : (1:ℝ)<2))).mpr
  norm_num only [Nat.cast_ofNat] at r
  linarith only [r]

private theorem h0 {n : ℕ} (height : 112 ≤ logReference n) : 0 ≤ height2 n := by
  unfold height2
  exact div_nonneg (by linarith only [height]) (log_nonneg (by norm_num))

def diagonalWeight (r : ℝ) (k : Cell) : ℝ :=
  dyad ((1/2:ℝ)*k.1)*HeadTailDiagonal.clip (3/2) 45 r k*sqrt (8+(k.2:ℝ)*log 2)

theorem diagonal_sum {n : ℕ} {terminal : ℕ → ℤ} (E : Finset ℕ) (T : ℕ → Finset Cell)
    (xp : 0 < reference n) (height : 112 ≤ logReference n)
    (choices : ∀ p∈ordinarySet (reference n),∃ w>0,(terminal p,w)∈law p)
    (wheel : ∀ e∈E,4001 ≤ e) (included : ∀ e∈E,T e⊆boxes n 0 terminal)
    {r : ℝ} (rad : 0.4949*dyad (height2 n/2) ≤ r) :
    (∑ e∈E,(e:ℝ)^(-(3/2):ℝ)*∑ k∈T e,diagonalWeight r k) ≤
      0.032*(dyad (0.22295*height2 n)*3.41422*
        HeadTailLowScalar.foldedWidth (height2 n)*HeadTailLowScalar.diagonalRoot (height2 n)) := by
  let h := height2 n
  have hge : 0 ≤ h := h0 height
  have A0 : 0 ≤ HeadTailLowScalar.foldedWidth h := by unfold HeadTailLowScalar.foldedWidth; positivity
  have lim1 : (0.4459:ℝ)*h ≤ 0.55*h :=
    mul_le_mul_of_nonneg_right (by norm_num) hge
  have lim2 : (0.4459:ℝ)*h ≤ h/2 := by linarith only [hge]
  have width_bound : HeadTailDiagonal.plateau 45 0.4949 h (0.55*h)+1+G (3/2) ≤
      HeadTailLowScalar.foldedWidth h := by
    have ww : HeadTailDiagonal.plateau 45 0.4949 h (0.55*h) ≤ 0.05*h+6.6 := by
      apply max_le (by positivity)
      linarith only [folded_log_width]
    unfold HeadTailLowScalar.foldedWidth
    linarith only [ww,G_three_halves]
  have root : sqrt (8+log 2*((0.55*h+h/2+1)/2-0.4459*h+G (1/2))) ≤
      HeadTailLowScalar.diagonalRoot h := by
    unfold HeadTailLowScalar.diagonalRoot
    apply sqrt_le_sqrt
    have rb : (0.55*h+h/2+1)/2-0.4459*h+G (1/2) ≤ 0.0791*h+0.5+3.41422 := by
      linarith only [G_half]
    simpa only [mul_comm (log (2:ℝ))] using
      add_le_add (le_refl (8:ℝ)) (mul_le_mul_of_nonneg_left rb (log_nonneg (by norm_num : (1:ℝ) ≤ 2)))
  have per (e : ℕ) (he : e∈E) :
      (∑ k∈T e,diagonalWeight r k) ≤ dyad (0.22295*h)*3.41422*
        HeadTailLowScalar.foldedWidth h*HeadTailLowScalar.diagonalRoot h := by
    have area (k : Cell) (hk : k∈T e) : (k.1:ℝ)+k.2 ≤ 0.55*h := by
      rw [show (0.55:ℝ)=gross by norm_num [gross]]
      exact (box_bounds xp height choices (included e he hk)).2.2
    have long (k : Cell) (hk : k∈T e) : (k.1:ℝ) ≤ 0.4459*h :=
      (box_bounds xp height choices (included e he hk)).1
    have d := HeadTailDiagonal.sum_diagonal_jensen (T e) (by norm_num : (0:ℝ) < 3/2)
      (by norm_num : (0:ℝ) < 0.4949) (by norm_num : (0.4949:ℝ) ≤ 45)
      (mul_nonneg (by norm_num) hge) lim1 lim2 (by norm_num : (0:ℝ) ≤ 8)
      (log_nonneg (by norm_num : (1:ℝ) ≤ 2)) rad area long
    have q : 0.4459*h/2=0.22295*h := by ring
    rw [q] at d
    have d0 : 0 ≤ HeadTailDiagonal.plateau 45 0.4949 h (0.55*h)+1+G (3/2) :=
      add_nonneg (add_nonneg (le_max_left _ _) zero_le_one) (G_pos (by norm_num)).le
    have pp := mul_le_mul_of_nonneg_right width_bound (dyad_pos (0.22295*h)).le
    have dyad0 := (dyad_pos (0.22295*h)).le
    have scaled0 := mul_nonneg A0 dyad0
    have gg := mul_le_mul pp G_half (G_pos (show (0:ℝ) < 1/2 by norm_num)).le scaled0
    have rr := mul_le_mul gg root (sqrt_nonneg _) (mul_nonneg scaled0 (show (0:ℝ) ≤ 3.41422 by norm_num))
    have src : (∑ k∈T e, diagonalWeight r k) ≤
        (HeadTailDiagonal.plateau 45 0.4949 h (0.55*h)+1+G (3/2))*dyad (0.22295*h)*G (1/2)*
          sqrt (8+log 2*((0.55*h+h/2+1)/2-0.4459*h+G (1/2))) := by
      simpa only [diagonalWeight,mul_comm (log (2:ℝ))] using d
    exact src.trans (rr.trans_eq (by ring))
  let B := dyad (0.22295*h)*3.41422*HeadTailLowScalar.foldedWidth h*HeadTailLowScalar.diagonalRoot h
  calc
    _ ≤ ∑ e∈E,(e:ℝ)^(-(3/2):ℝ)*B := sum_le_sum (fun e he =>
      mul_le_mul_of_nonneg_left (per e he) (rpow_nonneg (Nat.cast_nonneg _) _))
    _ = (∑ e∈E,(e:ℝ)^(-(3/2):ℝ))*B := by rw [sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (low_fold_positive_mass E wheel)
      (mul_nonneg (mul_nonneg (mul_nonneg (dyad_pos _).le (by norm_num)) A0) (sqrt_nonneg _))

private theorem stable_folded_rectangle {n : ℕ} {terminal : ℕ → ℤ} (E : Finset ℕ) (T : ℕ → Finset Cell)
    (xp : 0 < reference n) (height : 112 ≤ logReference n)
    (choices : ∀ p∈ordinarySet (reference n),∃ w>0,(terminal p,w)∈law p)
    (theta : Theta4) (wheel : ∀ e∈E,4001 ≤ e)
    (included : ∀ e∈E,T e⊆boxes n 0 terminal) {rho : ℕ → Cell → ℝ}
    (dom : ∀ e∈E,∀ k∈T e,rho e k ≤ foldedDensity n terminal e k.2)
    {a t sigma s smallCap C1 C2 C3 : ℝ} (apos : 0 < a) (tp : 0 < t) (sig : sigma ≤ 0.016)
    (massSmall : ∀ K : Finset ℕ, (∀ e∈K,4001 ≤ e) → (∑ e∈K,(e:ℝ)^(-s)) ≤ smallCap)
    (massLarge : ∀ K : Finset ℕ, (∀ e∈K,exp (lowerEdge gap sigma (height2 n) delta) ≤ (e:ℝ)) →
      (∑ e∈K,(e:ℝ)^(-s)) ≤ C3)
    (c1 : G a ≤ C1) (c2 : G t ≤ C2) (c3 : 0 ≤ C3) (small0 : 0 ≤ smallCap) :
    (∑ e∈E,(e:ℝ)^(-s)*∑ k∈T e,rho e k*dyad (a*k.1+(a+t)*k.2)) ≤
      dyad (a*(gross*height2 n)+t*shortCap gap (height2 n))*C1*
        (3*smallCap*windowMoment t gap sigma (height2 n) delta + C2*C3) := by
  have small e (he : e∈E) : 0 < e := (by decide : 0 < 4001).trans_le (wheel e he)
  have raw := folded_rectangle_sum E T xp height choices theta small apos tp sig included dom
    (massSmall _ (fun e he => wheel e (mem_filter.mp he).1))
    (massLarge _ (fun e he => le_of_not_gt (mem_filter.mp he).2))
  have f := mul_le_mul_of_nonneg_left c1 (dyad_pos (a*(gross*height2 n)+t*shortCap gap (height2 n))).le
  have add := add_le_add (le_refl (3*smallCap*windowMoment t gap sigma (height2 n) delta))
    (mul_le_mul_of_nonneg_right c2 c3)
  have h := mul_le_mul f add
    (add_nonneg (by positivity [moment_nonneg tp height sig]) (mul_nonneg (G_pos tp).le c3))
    (mul_nonneg (dyad_pos _).le ((G_pos apos).le.trans c1))
  exact raw.trans h

theorem positive_sum {n : ℕ} {terminal : ℕ → ℤ} (E : Finset ℕ) (T : ℕ → Finset Cell)
    (xp : 0 < reference n) (height : 112 ≤ logReference n)
    (choices : ∀ p∈ordinarySet (reference n),∃ w>0,(terminal p,w)∈law p)
    (theta : Theta4) (wheel : ∀ e∈E,4001 ≤ e) (included : ∀ e∈E,T e⊆boxes n 0 terminal)
    {rho : ℕ → Cell → ℝ} (dom : ∀ e∈E,∀ k∈T e,rho e k ≤ foldedDensity n terminal e k.2) :
    (∑ e∈E,(e:ℝ)^(-(3/2):ℝ)*∑ k∈T e,rho e k*dyad ((1/2:ℝ)*k.1+k.2)) ≤
      dyad (0.353075*height2 n)*3.41422*
        ((3*0.032)*windowMoment (1/2) 0.1041 0.0132 (height2 n) 0.0005+
          (3*3.41422)*HeadTailLowScalar.positiveFoldTail (height2 n)) := by
  let h := height2 n
  let C := 3*HeadTailLowScalar.positiveFoldTail h
  have de : delta=(0.0005:ℝ) := by norm_num [delta]
  have large (K : Finset ℕ) (k : ∀ e∈K,exp (lowerEdge gap 0.0132 h delta) ≤ (e:ℝ)) :
      (∑ e∈K,(e:ℝ)^(-(3/2):ℝ)) ≤ C := by
    have z := positive_large_tail K (lower_for_moments height (show (0.0132:ℝ) ≤ 0.016 by norm_num)) k
    simpa only [C,HeadTailLowScalar.positiveFoldTail,gap_eq,de] using z
  have z := stable_folded_rectangle E T xp height choices theta wheel included dom
    (a:=1/2) (t:=1/2) (sigma:=0.0132) (s:=3/2) (C3:=C)
    (by norm_num) (by norm_num) (by norm_num) low_fold_positive_mass large G_half G_half
    (by unfold C HeadTailLowScalar.positiveFoldTail; positivity) (by norm_num)
  have expo : (1/2:ℝ)*(gross*h)+(1/2:ℝ)*shortCap gap h=0.353075*h := by
    rw [gap_eq]
    unfold shortCap
    norm_num [gross]
    ring
  have coeff : (1/2+1/2:ℝ)=1 := by norm_num
  rw [coeff,expo,gap_eq,de] at z
  simp only [one_mul] at z
  exact z.trans_eq (by unfold C; ring)

theorem inverse_sum {n : ℕ} {terminal : ℕ → ℤ} (E : Finset ℕ) (T : ℕ → Finset Cell)
    (xp : 0 < reference n) (height : 112 ≤ logReference n)
    (choices : ∀ p∈ordinarySet (reference n),∃ w>0,(terminal p,w)∈law p)
    (theta : Theta4) (wheel : ∀ e∈E,4001 ≤ e) (included : ∀ e∈E,T e⊆boxes n 0 terminal)
    {rho : ℕ → Cell → ℝ} (dom : ∀ e∈E,∀ k∈T e,rho e k ≤ foldedDensity n terminal e k.2) :
    (∑ e∈E,(e:ℝ)^(-(9/4):ℝ)*∑ k∈T e,rho e k*dyad ((5/4:ℝ)*k.1+(3/2:ℝ)*k.2)) ≤
      dyad (0.7265375*height2 n)*1.72548*
        ((3*0.000026)*windowMoment (1/4) 0.1041 0.016 (height2 n) 0.0005+
          (2*6.2853)*HeadTailLowScalar.inverseFoldTail (height2 n)) := by
  let h := height2 n
  let C := 2*HeadTailLowScalar.inverseFoldTail h
  have de : delta=(0.0005:ℝ) := by norm_num [delta]
  have large (K : Finset ℕ) (k : ∀ e∈K,exp (lowerEdge gap 0.016 h delta) ≤ (e:ℝ)) :
      (∑ e∈K,(e:ℝ)^(-(9/4):ℝ)) ≤ C := by
    have z := inverse_large_tail K (lower_for_moments height (show (0.016:ℝ) ≤ 0.016 by norm_num)) k
    simpa only [C,HeadTailLowScalar.inverseFoldTail,gap_eq,de] using z
  have z := stable_folded_rectangle E T xp height choices theta wheel included dom
    (a:=5/4) (t:=1/4) (sigma:=0.016) (s:=9/4) (C3:=C)
    (by norm_num) (by norm_num) (by norm_num) low_fold_inverse_mass large G_five_quarters G_quarter
    (by unfold C HeadTailLowScalar.inverseFoldTail; positivity) (by norm_num)
  have expo : (5/4:ℝ)*(gross*h)+(1/4:ℝ)*shortCap gap h=0.7265375*h := by
    rw [gap_eq]
    unfold shortCap
    norm_num [gross]
    ring
  have coeff : (5/4+1/4:ℝ)=3/2 := by norm_num
  rw [coeff,expo,gap_eq,de] at z
  exact z.trans_eq (by unfold C; ring)

end

end OppermannP2.ShiftedFoldMoments

#print axioms OppermannP2.ShiftedFoldMoments.folded_rectangle

#print axioms OppermannP2.ShiftedFoldMoments.folded_rectangle_sum

#print axioms OppermannP2.ShiftedFoldMoments.diagonal_sum
#print axioms OppermannP2.ShiftedFoldMoments.positive_sum
#print axioms OppermannP2.ShiftedFoldMoments.inverse_sum
