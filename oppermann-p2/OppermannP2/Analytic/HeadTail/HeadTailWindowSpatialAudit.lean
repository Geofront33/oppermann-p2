import OppermannP2.Analytic.HeadTail.HeadTailWindowMomentAudit
import OppermannP2.Analytic.HeadTail.HeadTailWindowBandAudit

/-! Dyadic short boxes realize the analytic constants of the head-tail
sieve moment without an enumeration of the occupied boxes. -/
namespace OppermannP2.HeadTailWindowMoment

open Finset Real
open PrefixCrossedMomentsAudit (dyad G)
open HeadTailPairDensity (PairSupport primeBand mem_primeBand)
open HeadTailWindowBand (inclusiveMass mass_le_inclusive card_pair_length)
open LegendreP2.DyadicPrimeMass (Theta4)
open private dyad_pos dyad_order dyad_add from OppermannP2.Analytic.HeadTail.PrefixCrossedMomentsAudit
open private geometric_from_top from OppermannP2.Analytic.HeadTail.HeadTailDiagonalAudit

noncomputable section

def shortCap (c h : ℝ) : ℝ := 3*c/2*h

def lowerEdge (c sigma h delta : ℝ) : ℝ := (c/2-sigma)*h*log 2-delta

def bandLow (c h delta : ℝ) (j : ℕ) : ℝ := (c*h/2-(shortCap c h-j))*log 2-delta

def bandHigh (c h : ℝ) (j : ℕ) : ℝ := (c*h/2+(shortCap c h-j))*log 2

def windowLin (a : ℝ) : ℝ := 2*log 2/a

def windowEps (a delta : ℝ) : ℝ := delta/a+151.3/(4*a^4)+181.56/a^5+exp (-a)

def windowGamma (c sigma h : ℝ) : ℝ := (1+dyad ((3*sigma-c/2)*h))/2

def windowMoment (t c sigma h delta : ℝ) : ℝ :=
  let a := lowerEdge c sigma h delta
  windowGamma c sigma h*squareMoment (dyad (-t)) (windowLin a) (windowEps a delta)+
    dyad (-t*(sigma*h))*G t

private theorem dyad_exp (s : ℝ) : dyad s = exp (s*log 2) := by
  unfold dyad
  rw [rpow_def_of_pos (by norm_num : (0:ℝ) < 2),mul_comm]

private theorem cast_axis (j : ℕ) : ((2^j:ℕ):ℝ) = dyad (j:ℝ) := by
  push_cast
  unfold dyad
  exact (rpow_natCast _ _).symm

/-- A short box near the top has a uniform affine majorant for
the reciprocal sum over its two compulsory prime factors. -/
theorem band_envelope (j : ℕ) {c sigma h delta : ℝ} (d0 : 0 ≤ delta)
    (cap : (j:ℝ) ≤ shortCap c h) (near : shortCap c h-j ≤ sigma*h)
    (lo : 4 ≤ lowerEdge c sigma h delta) :
    inclusiveMass (bandLow c h delta j) (bandHigh c h j) ≤
      windowLin (lowerEdge c sigma h delta)*(shortCap c h-j)+
        windowEps (lowerEdge c sigma h delta) delta := by
  let a := lowerEdge c sigma h delta
  let x := bandLow c h delta j
  let y := bandHigh c h j
  have ll : 0 ≤ log (2:ℝ) := log_nonneg (by norm_num)
  have ax : a ≤ x := by
    unfold a x lowerEdge bandLow
    nlinarith only [mul_nonneg ll (sub_nonneg.mpr near)]
  have ap : 0 < a := by linarith only [lo]
  have xp : 0 < x := ap.trans_le ax
  have widths : y-x = 2*log 2*(shortCap c h-j)+delta := by unfold x y bandLow bandHigh; ring
  have width0 : 0 ≤ y-x := by
    rw [widths]
    exact add_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr cap)) d0
  have divPart := div_le_div_of_nonneg_left width0 ap ax
  have rx4 : (151.3:ℝ)/(4*x^4) ≤ 151.3/(4*a^4) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ap.le ax 4) (by norm_num)
  have rx5 : (181.56:ℝ)/x^5 ≤ 181.56/a^5 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    exact pow_le_pow_left₀ ap.le ax 5
  have ex := exp_le_exp.mpr (neg_le_neg ax)
  change inclusiveMass x y ≤ windowLin a*(shortCap c h-j)+windowEps a delta
  unfold inclusiveMass windowLin windowEps
  rw [widths] at divPart ⊢
  simp only [add_div] at divPart ⊢
  linarith only [divPart,rx4,rx5,ex,
    show 2*log (2:ℝ)*(shortCap c h-j)/a=2*log 2/a*(shortCap c h-j) by ring]

/-- Exact top-window factor (\gamma) from counting each unordered pair
on the dyadic interval, retaining the single possible endpoint multiple. -/
theorem pair_density_top (theta : Theta4) (S : Finset ℕ) (j : ℕ) {c sigma h delta : ℝ}
    (d0 : 0 ≤ delta) (cap : (j:ℝ) ≤ shortCap c h) (near : shortCap c h-j ≤ sigma*h)
    (lo : 4 ≤ lowerEdge c sigma h delta)
    (box : S⊆Ico (2^j) (2*(2^j)))
    (cover : PairSupport (primeBand (bandLow c h delta j) (bandHigh c h j)) S) :
    (S.card:ℝ)/dyad j ≤
      windowGamma c sigma h*
        (windowLin (lowerEdge c sigma h delta)*(shortCap c h-j)+
          windowEps (lowerEdge c sigma h delta) delta)^2 := by
  let N := dyad (j:ℝ)
  let a := bandLow c h delta j
  let b := bandHigh c h j
  let P := primeBand a b
  let z := dyad ((3*sigma-c/2)*h)
  let C := windowLin (lowerEdge c sigma h delta)*(shortCap c h-j)+
          windowEps (lowerEdge c sigma h delta) delta
  have ll : 0 ≤ log (2:ℝ) := log_nonneg (by norm_num)
  have thick : (lowerEdge c sigma h delta) ≤ a := by
    unfold lowerEdge a bandLow
    nlinarith only [mul_nonneg ll (sub_nonneg.mpr near)]
  have ab : a ≤ b := by
    unfold a b bandLow bandHigh
    nlinarith only [mul_nonneg ll (sub_nonneg.mpr cap),d0]
  have axes (m : ℕ) (hm : m∈S) : N ≤ (m:ℝ) ∧ (m:ℝ) < 2*N := by
    obtain ⟨left,right⟩ := mem_Ico.mp (box hm)
    unfold N
    rw [←cast_axis]
    exact ⟨by exact_mod_cast left,by exact_mod_cast right⟩
  have support (p : ℕ) (hp : p∈P) := mem_primeBand.mp hp
  have prods (p : ℕ) (hp : p∈P) (q : ℕ) (hq : q∈P) (_ : p≠q) : (p:ℝ)*q ≤ N*z := by
    have hi := mul_le_mul (support p hp).2.2 (support q hq).2.2
      (Nat.cast_nonneg q) (exp_pos _).le
    rw [←exp_add] at hi
    apply hi.trans
    unfold N z
    rw [←dyad_add,dyad_exp]
    apply exp_le_exp.mpr
    unfold b bandHigh
    dsimp only [shortCap] at near ⊢
    nlinarith only [mul_nonneg ll (sub_nonneg.mpr near)]
  have count := card_pair_length S P (dyad_pos _)
    (show 0 ≤ z from (dyad_pos _).le) axes cover (fun p hp => (support p hp).1) prods
  have massCap : HeadTailPairDensity.mass P ≤ C :=
    (mass_le_inclusive theta P (lo.trans thick) ab support).trans (band_envelope j d0 cap near lo)
  have mass0 : 0 ≤ HeadTailPairDensity.mass P := by unfold HeadTailPairDensity.mass; positivity
  have g0 : 0 ≤ (1+z)/2 := by unfold z; exact div_nonneg (add_nonneg zero_le_one (dyad_pos _).le) (by norm_num)
  have ac := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ mass0 massCap 2)
    (mul_nonneg (dyad_pos (j:ℝ)).le g0)
  change (S.card:ℝ)/N ≤ ((1+z)/2)*C^2
  apply (div_le_iff₀ (dyad_pos _)).mpr
  exact count.trans (ac.trans_eq (by ring))

/-- The common one-dimensional moment on any finite family of short
boxes. The pair witness is required only in the upper window. -/
theorem sum_short_box_density (theta : Theta4) (I : Finset ℕ) (axis : ℕ → Finset ℕ)
    {t c sigma h delta : ℝ} (tp : 0 < t) (d0 : 0 ≤ delta)
    (lo : 4 ≤ lowerEdge c sigma h delta)
    (cap : ∀ j∈I,(j:ℝ) ≤ shortCap c h)
    (box : ∀ j∈I,axis j⊆Ico (2^j) (2*(2^j)))
    (cover : ∀ j∈I,shortCap c h-j ≤ sigma*h →
      PairSupport (primeBand (bandLow c h delta j) (bandHigh c h j)) (axis j)) :
    (∑ j∈I,((axis j).card:ℝ)/dyad j * dyad (-t*(shortCap c h-j))) ≤
      windowMoment t c sigma h delta := by
  have ap : 0 < lowerEdge c sigma h delta := by linarith only [lo]
  have gamma0 : 0 ≤ windowGamma c sigma h := by
    unfold windowGamma
    exact div_nonneg (add_nonneg zero_le_one (dyad_pos _).le) (by norm_num)
  have lin0 : 0 ≤ windowLin (lowerEdge c sigma h delta) := by unfold windowLin; positivity
  have eps0 : 0 ≤ windowEps (lowerEdge c sigma h delta) delta := by unfold windowEps; positivity
  apply window_split I tp gamma0 lin0 eps0 cap
  · intro j hj
    have cnt := card_le_card (box j hj)
    rw [Nat.card_Ico,show 2*(2^j:ℕ)-2^j=2^j by omega] at cnt
    apply (div_le_iff₀ (dyad_pos _)).mpr
    rw [one_mul,←cast_axis]
    exact_mod_cast cnt
  · intro j hj hjn
    exact pair_density_top theta (axis j) j d0 (cap j hj) hjn lo (box j hj) (cover j hj hjn)

end

end OppermannP2.HeadTailWindowMoment

#print axioms OppermannP2.HeadTailWindowMoment.sum_short_box_density
