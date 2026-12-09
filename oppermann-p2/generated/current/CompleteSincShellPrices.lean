import ImprovedInverseMoments

/-! Sum the complete sinc prices by one area bound. A long-axis lower
bound supplies the short-axis endpoint for the mixed moment. -/

namespace OppermannP2.CompleteSincShellPrices

open Finset
open LegendreP2.FullScore (Cell)
open PrefixCrossedMomentsAudit (dyad G)
open private dyad_add dyad_pos G_pos from OppermannP2.Analytic.HeadTail.PrefixCrossedMomentsAudit
open private geometric_from_top from OppermannP2.Analytic.HeadTail.HeadTailDiagonalAudit

noncomputable section

theorem positive_moment (T : Finset Cell) {h : ℝ} {rho : Cell → ℝ}
    (area : ∀ k ∈ T, (k.1:ℝ)+k.2 ≤ 0.55*h)
    (long : ∀ k ∈ T, 0.426*h ≤ (k.1:ℝ))
    (unit : ∀ k ∈ T, rho k ≤ 1) :
    (∑ k ∈ T, rho k*dyad ((1/2:ℝ)*k.1+k.2-(3/8:ℝ)*h)) ≤
      dyad (-0.038*h)*G (1/2)*G (1/2) := by
  have short (k : Cell) (hk : k ∈ T) : (k.2:ℝ) ≤ 0.124*h := by
    linarith only [area k hk,long k hk]
  have bound := ImprovedInverseMoments.mixed_moment T (a:=1/2) (t:=1/2)
    (by norm_num) (by norm_num) area short unit
  rw [show (1/2+1/2:ℝ)=1 by norm_num,show (1/2:ℝ)*(0.55*h)+(1/2:ℝ)*(0.124*h)=0.337*h by ring] at bound
  simp only [one_mul] at bound
  have shift := mul_le_mul_of_nonneg_right bound (dyad_pos (-(3/8:ℝ)*h)).le
  rw [sum_mul] at shift
  have term (k : Cell) :
      rho k*dyad ((1/2:ℝ)*k.1+k.2)*dyad (-(3/8:ℝ)*h) =
        rho k*dyad ((1/2:ℝ)*k.1+k.2-(3/8:ℝ)*h) := by
    rw [mul_assoc,←dyad_add]
    congr 1
    ring
  simp_rw [term] at shift
  convert shift using 1
  rw [show (-0.038:ℝ)*h=0.337*h+(-(3/8:ℝ)*h) by ring,dyad_add]
  ring

/-- Reflect a finite descending progression through its last index to use
the same discrete majorant as for an increasing progression. -/
private theorem geometric_from_bottom (S : Finset ℕ) {B t : ℝ} (tp : 0 < t)
    (bottom : ∀ i ∈ S, B ≤ (i:ℝ)) :
    (∑ i ∈ S, dyad (t*(B-i))) ≤ G t := by
  by_cases nonempty : S.Nonempty
  · let K := S.max' nonempty
    have kTop (i : ℕ) (hi : i ∈ S) : i ≤ K := S.le_max' i hi
    let reflect := fun i : ℕ => K-i
    have inj : Set.InjOn reflect S := by
      intro i hi j hj eq
      have il := kTop i hi
      have jl := kTop j hj
      dsimp [reflect] at eq
      omega
    have bend (i : ℕ) (hi : i ∈ S) : t*(reflect i:ℝ)+t*(B-K) = t*(B-i) := by
      unfold reflect
      rw [Nat.cast_sub (kTop i hi)]
      ring
    have weights : ∀ j ∈ S.image reflect, t*(j:ℝ)+t*(B-K) ≤ 0 := by
      intro j hj
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      rw [bend i hi]
      exact mul_nonpos_of_nonneg_of_nonpos tp.le (sub_nonpos.mpr (bottom i hi))
    have bound := geometric_from_top (S.image reflect) (v:=0) tp weights
    rw [sum_image inj] at bound
    calc
      _ = ∑ i ∈ S, dyad (t*(reflect i:ℝ)+t*(B-K)) :=
        sum_congr rfl (fun i hi => congrArg dyad (bend i hi).symm)
      _ ≤ _ := by simpa only [dyad,Real.rpow_zero,mul_one] using bound
  · rw [not_nonempty_iff_eq_empty.mp nonempty,sum_empty]
    exact (G_pos tp).le

/-- The high-long prices use the long-index fibres. Summing the short
coordinate with exponent one gives the smaller geometric factor two. -/
theorem positive_long_moment (T : Finset Cell) {h : ℝ} {rho : Cell → ℝ}
    (area : ∀ k ∈ T, (k.1:ℝ)+k.2 ≤ 0.55*h)
    (long : ∀ k ∈ T, 0.426*h ≤ (k.1:ℝ))
    (unit : ∀ k ∈ T, rho k ≤ 1) :
    (∑ k ∈ T, rho k*dyad ((1/2:ℝ)*k.1+k.2-(3/8:ℝ)*h)) ≤
      dyad (-0.038*h)*2*G (1/2) := by
  let S := T.image Prod.swap
  have sArea (k : Cell) (hk : k ∈ S) : (k.1:ℝ)+k.2 ≤ 0.55*h := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hk
    simpa only [Prod.fst_swap,Prod.snd_swap,add_comm] using area v hv
  have sUnit (k : Cell) (hk : k ∈ S) : rho k.swap ≤ 1 := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hk
    simpa only [Prod.swap_swap] using unit v hv
  have bottom (i : ℕ) (hi : i ∈ S.image Prod.snd) : 0.426*h ≤ (i:ℝ) := by
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hk
    exact long v hv
  have geom := geometric_from_bottom (S.image Prod.snd) (t:=1/2) (by norm_num) bottom
  have bound := HeadTailWindowMoment.mixed_from_short S (rho:=fun k => rho k.swap)
    (profile:=fun _ => 1) (a:=1) (t:= -(1/2)) (B:=0.426*h) (C:=G (1/2))
    (by norm_num) sArea sUnit (fun _ _ => zero_le_one) (by simpa only [neg_neg,one_mul] using geom)
  have g : G 1 = 2 := by
    unfold PrefixCrossedMomentsAudit.G dyad
    rw [Real.rpow_neg_one]
    norm_num
  rw [show (1+ -(1/2):ℝ)=1/2 by norm_num,show (1:ℝ)*(0.55*h)+ (-(1/2))*(0.426*h)=0.337*h by ring,g] at bound
  dsimp only [S] at bound
  rw [sum_image Prod.swap_injective.injOn] at bound
  simp only [Prod.fst_swap,Prod.snd_swap,Prod.swap_swap,one_mul] at bound
  have shift := mul_le_mul_of_nonneg_right bound (dyad_pos (-(3/8:ℝ)*h)).le
  rw [sum_mul] at shift
  have term (k : Cell) :
      rho k*dyad ((k.2:ℝ)+(1/2:ℝ)*k.1)*dyad (-(3/8:ℝ)*h) =
        rho k*dyad ((1/2:ℝ)*k.1+k.2-(3/8:ℝ)*h) := by
    rw [mul_assoc,←dyad_add]
    congr 1
    ring
  simp_rw [term] at shift
  convert shift using 1
  rw [show (-0.038:ℝ)*h=0.337*h+(-(3/8:ℝ)*h) by ring,dyad_add]
  ring

theorem inverse_moment (T : Finset Cell) {h : ℝ} (h0 : 0 ≤ h)
    (area : ∀ k ∈ T, (k.1:ℝ)+k.2 ≤ 0.55*h)
    (short : ∀ k ∈ T, (k.2:ℝ) ≤ 0.1584*h) :
    (∑ k ∈ T, dyad ((5/4:ℝ)*((k.1:ℝ)+k.2)-(3/4:ℝ)*h)) ≤
      dyad (-0.0625*h)*G (5/4)*(0.1584*h+1) := by
  have bound := ImprovedInverseMoments.level_moment T (rho:=fun _ => 1) (a:=5/4)
    (by norm_num) (by positivity) area short (fun _ _ => le_rfl)
  simp only [one_mul] at bound
  have shift := mul_le_mul_of_nonneg_right bound (dyad_pos (-(3/4:ℝ)*h)).le
  rw [sum_mul] at shift
  have term (k : Cell) :
      dyad ((5/4:ℝ)*k.1+(5/4:ℝ)*k.2)*dyad (-(3/4:ℝ)*h) =
        dyad ((5/4:ℝ)*((k.1:ℝ)+k.2)-(3/4:ℝ)*h) := by
    rw [←dyad_add]
    congr 1
    ring
  simp_rw [term] at shift
  convert shift using 1
  rw [show (-0.0625:ℝ)*h=(5/4:ℝ)*(0.55*h)+(-(3/4:ℝ)*h) by ring,dyad_add]
  ring

#print axioms positive_moment
#print axioms positive_long_moment
#print axioms inverse_moment

end
end OppermannP2.CompleteSincShellPrices
