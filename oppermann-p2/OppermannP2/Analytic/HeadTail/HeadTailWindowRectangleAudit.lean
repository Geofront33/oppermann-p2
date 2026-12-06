import OppermannP2.Analytic.HeadTail.HeadTailWindowSpatialAudit

/-! One area estimate converts either off-diagonal rectangle sum to
the same short-axis density moment. -/
namespace OppermannP2.HeadTailWindowMoment

open Finset Real
open PrefixCrossedMomentsAudit (dyad G)
open HeadTailPairDensity (PairSupport primeBand)
open LegendreP2.DyadicPrimeMass (Theta4)
open private dyad_pos dyad_add G_pos from OppermannP2.Analytic.HeadTail.PrefixCrossedMomentsAudit
open private geometric_from_top from OppermannP2.Analytic.HeadTail.HeadTailDiagonalAudit

noncomputable section

/-- Sum the long coordinate on each fibre with the area bound. The
profile may be a common bound for larger short projections. -/
theorem mixed_from_short (T : Finset (ℕ×ℕ)) {rho : ℕ×ℕ → ℝ} {profile : ℕ → ℝ}
    {a t area B C : ℝ} (ap : 0 < a)
    (area_cap : ∀ k∈T, (k.1:ℝ)+k.2 ≤ area)
    (dom : ∀ k∈T,rho k ≤ profile k.2)
    (prof0 : ∀ j∈T.image Prod.snd, 0 ≤ profile j)
    (short : (∑ j∈T.image Prod.snd,profile j*dyad (-t*(B-j))) ≤ C) :
    (∑ k∈T,rho k*dyad (a*k.1+(a+t)*k.2)) ≤ dyad (a*area+t*B)*G a*C := by
  let J := T.image Prod.snd
  let fibre (j : ℕ) := T.filter (fun k => k.2=j)
  let longs (j : ℕ) := (fibre j).image Prod.fst
  let G0 := dyad (a*area+t*B)*G a
  have fibre_bound (j : ℕ) (hj : j∈J) :
      (∑ k∈fibre j,rho k*dyad (a*k.1+(a+t)*k.2)) ≤
        G0*(profile j*dyad (-t*(B-j))) := by
    have weight0 := mul_nonneg (prof0 j hj)
      (dyad_pos ((a+t)*(j:ℝ))).le
    have support (i : ℕ) (hi : i∈longs j) : a*(i:ℝ)+0≤a*(area-j) := by
      obtain ⟨⟨u,v⟩,hm,rfl⟩ := mem_image.mp hi
      obtain ⟨hm,eq⟩ := mem_filter.mp hm
      change v=j at eq
      subst v
      simpa only [add_zero] using mul_le_mul_of_nonneg_left
        (le_sub_iff_add_le.mpr (area_cap (u,j) hm)) ap.le
    have geom : (∑ i∈longs j,dyad (a*i)) ≤ G a*dyad (a*(area-j)) := by
      simpa only [add_zero] using geometric_from_top (longs j) ap support
    calc
      _ ≤ ∑ k∈fibre j,(profile j*dyad ((a+t)*j))*dyad (a*k.1) := by
        apply sum_le_sum
        intro k hk
        have ⟨hm,same⟩ := mem_filter.mp hk
        change k.2=j at same
        refine (mul_le_mul_of_nonneg_right (dom k hm) (dyad_pos _).le).trans_eq ?_
        rw [same,dyad_add]
        ring
      _ = (profile j*dyad ((a+t)*j))*(∑ i∈longs j,dyad (a*i)) := by
        rw [mul_sum]
        dsimp only [longs]
        rw [sum_image]
        intro k hk l hl eq
        exact Prod.ext eq ((mem_filter.mp hk).2.trans (mem_filter.mp hl).2.symm)
      _ ≤ (profile j*dyad ((a+t)*j))*(G a*dyad (a*(area-j))) :=
        mul_le_mul_of_nonneg_left geom weight0
      _ = _ := by
        have ex : (a+t)*(j:ℝ)+a*(area-j)=(a*area+t*B)+(-t*(B-j)) := by ring
        have eq := congrArg dyad ex
        rw [dyad_add,dyad_add] at eq
        unfold G0
        calc
          _ = profile j*G a*(dyad ((a+t)*j)*dyad (a*(area-j))) := by ring
          _ = _ := by rw [eq]; ring
  rw [←sum_fiberwise_of_maps_to (t:=J) (fun k hk => mem_image_of_mem Prod.snd hk)
    (fun k : ℕ×ℕ => rho k*dyad (a*k.1+(a+t)*k.2))]
  have nonneg : 0 ≤ G0 := mul_nonneg (dyad_pos _).le (G_pos ap).le
  exact (sum_le_sum (fun j hj => fibre_bound j hj)).trans
    (by rw [←mul_sum]; exact mul_le_mul_of_nonneg_left short nonneg)

/-- Both oscillatory short-axis moments follow from the same actual
pair witness. Rates (a,t) are (1/2,1/2) and (5/4,1/4). -/
theorem sum_rectangle_density (theta : Theta4) (T : Finset (ℕ×ℕ)) (axis : ℕ → Finset ℕ)
    {rho : ℕ×ℕ → ℝ} {a t c sigma h delta area : ℝ} (ap : 0 < a) (tp : 0 < t) (d0 : 0 ≤ delta)
    (lo : 4 ≤ lowerEdge c sigma h delta)
    (area_cap : ∀ k∈T,(k.1:ℝ)+k.2 ≤ area)
    (cap : ∀ j∈T.image Prod.snd,(j:ℝ) ≤ shortCap c h)
    (box : ∀ j∈T.image Prod.snd,axis j⊆Ico (2^j) (2*(2^j)))
    (dom : ∀ k∈T,rho k ≤ ((axis k.2).card:ℝ)/dyad k.2)
    (cover : ∀ j∈T.image Prod.snd,shortCap c h-j ≤ sigma*h →
      PairSupport (primeBand (bandLow c h delta j) (bandHigh c h j)) (axis j)) :
    (∑ k∈T,rho k*dyad (a*k.1+(a+t)*k.2)) ≤
      dyad (a*area+t*shortCap c h)*G a*windowMoment t c sigma h delta :=
  mixed_from_short T ap area_cap dom
    (fun j _ => div_nonneg (Nat.cast_nonneg _) (dyad_pos (j:ℝ)).le)
    (sum_short_box_density theta _ axis tp d0 lo cap box cover)

end

end OppermannP2.HeadTailWindowMoment

#print axioms OppermannP2.HeadTailWindowMoment.sum_rectangle_density
