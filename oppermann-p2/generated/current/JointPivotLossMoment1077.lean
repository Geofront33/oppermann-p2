import PositiveNarrowRay

/-! The near part is a genuine two-coordinate moment. Large area loss
and large short loss each consume a geometric tail. -/

namespace OppermannP2.JointPivotLossMoment1077

open Finset Real
open LegendreP2.FullScore (Cell)
open PrefixCrossedMomentsAudit (dyad)
open PositiveNarrowRay (deficit_sum)
open private dyad_add dyad_pos from OppermannP2.Analytic.HeadTail.PrefixCrossedMomentsAudit
open scoped Classical

noncomputable section

local notation "G" => PrefixCrossedMomentsAudit.G

def lossWeight (k : ℕ) : ℝ := dyad (-(1/2:ℝ)*(k:ℝ))

def areaMoment (longBins : ℕ) (near : ℕ → ℕ → ℝ) (area : ℕ → ℝ) (k : ℕ) : ℝ :=
  (∑ l∈range longBins,near k l*lossWeight l)+area k*lossWeight longBins*G (1/2)

def crossedMoment (longBins shortBins : ℕ) (near : ℕ → ℕ → ℝ) (area : ℕ → ℝ)
    (shortTail : ℝ) : ℝ :=
  (∑ k∈range shortBins,areaMoment longBins near area k*lossWeight k)+
    (shortTail*G (1/2))*lossWeight shortBins*G (1/2)

private theorem geometric_nonneg : 0 ≤ G (1/2) := by
  have q : dyad (-(1/2:ℝ)) < 1 :=
    (rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2)
      (by norm_num : (-(1/2:ℝ))<0)).trans_eq (rpow_zero _)
  exact inv_nonneg.mpr (sub_nonneg.mpr q.le)

/-- Each floor interval contains at most one integer axis position. The
same pair of finite loss indices is therefore sufficient at every height. -/
theorem crossed_two_loss (T : Finset Cell) {top short : ℝ}
    (valid : ∀ x∈T,(x.2:ℝ) ≤ short ∧ (x.1:ℝ)+x.2 ≤ top) (longBins shortBins : ℕ)
    (near : ℕ → ℕ → ℝ) (area : ℕ → ℝ) (shortTail : ℝ) (weight : Cell → ℝ)
    (n0 : ∀ k l, 0 ≤ near k l) (a0 : ∀ k, 0 ≤ area k) (s0 : 0 ≤ shortTail)
    (cap : ∀ x∈T, let k := ⌊short-(x.2:ℝ)⌋₊
      let l := ⌊top-(x.2:ℝ)-(x.1:ℝ)⌋₊
      weight x ≤ if k < shortBins then (if l < longBins then near k l else area k) else shortTail) :
    (∑ x∈T,weight x*dyad ((x.1:ℝ)/2+x.2)) ≤
      dyad ((top+short)/2)*crossedMoment longBins shortBins near area shortTail := by
  let J := T.image Prod.snd
  let fibre (j : ℕ) := T.filter fun x => x.2=j
  let I (j : ℕ) := (fibre j).image Prod.fst
  let inner (j : ℕ) := ∑ i∈I j,weight (i,j)*dyad (-(1/2:ℝ)*(top-(j:ℝ)-(i:ℝ)))
  have member (j i : ℕ) (hi : i∈I j) : (i,j)∈T := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    obtain ⟨inside,same⟩ := mem_filter.mp hx
    simpa only [←same,Prod.eta] using inside
  have jcap (j) (hj : j∈J) : (j:ℝ) ≤ short := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
    exact (valid x hx).1
  have icap (j i : ℕ) (hi : i∈I j) : (i:ℝ) ≤ top-(j:ℝ) :=
    le_sub_iff_add_le.mpr (valid _ (member j i hi)).2
  have per (j : ℕ) :
      inner j ≤ if ⌊short-(j:ℝ)⌋₊ < shortBins then
        areaMoment longBins near area ⌊short-(j:ℝ)⌋₊ else shortTail*G (1/2) := by
    let k := ⌊short-(j:ℝ)⌋₊
    change inner j ≤ if k < shortBins then areaMoment longBins near area k else shortTail*G (1/2)
    by_cases close : k < shortBins
    · rw [ite_eq_left close]
      have localCap (i) (hi : i∈I j) :
          weight (i,j) ≤ if ⌊top-(j:ℝ)-(i:ℝ)⌋₊ < longBins then
            near k ⌊top-(j:ℝ)-(i:ℝ)⌋₊ else area k := by
        simpa only [k,Prod.snd,Prod.fst,ite_eq_left close] using cap (i,j) (member j i hi)
      exact deficit_sum (I j) (A:=top-(j:ℝ)) (t:=1/2) (by norm_num) longBins
        (icap j) (near k) (n0 k) (wTail:=area k) (a0 k) (fun i => weight (i,j)) localCap
    · rw [ite_eq_right close]
      have localCap (i) (hi : i∈I j) : weight (i,j) ≤ shortTail := by
        simpa only [k,Prod.snd,Prod.fst,ite_eq_right close] using cap (i,j) (member j i hi)
      have paid := deficit_sum (I j) (A:=top-(j:ℝ)) (t:=1/2) (by norm_num) 0
        (icap j) (fun _ => 0) (by simp) (wTail:=shortTail) s0 (fun i => weight (i,j))
        (fun i hi => by simpa using localCap i hi)
      simpa [inner,dyad] using paid
  have rewrite_sum : (∑ x∈T,weight x*dyad ((x.1:ℝ)/2+x.2)) =
      dyad ((top+short)/2) * ∑ j∈J,inner j*dyad (-(1/2:ℝ)*(short-(j:ℝ))) := by
    let f (x : Cell) := weight x*dyad ((x.1:ℝ)/2+x.2)
    change (∑ x∈T,f x) = _
    have byShort := sum_fiberwise_of_maps_to (s:=T) (t:=J) (g:=Prod.snd)
      (fun x hx => mem_image_of_mem Prod.snd hx) f
    rw [←byShort,mul_sum]
    apply sum_congr rfl
    intro j _
    have inj : Set.InjOn Prod.fst (↑(fibre j) : Set Cell) := by
      intro x hx y hy eq
      exact Prod.ext eq ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
    unfold inner I fibre
    rw [sum_image inj,sum_mul,mul_sum]
    apply sum_congr rfl
    intro x hx
    have jx : x.2=j := (mem_filter.mp hx).2
    have id : (x.1,j)=x := Prod.ext rfl jx.symm
    unfold f
    rw [id,jx]
    have expEq : (x.1:ℝ)/2+j =
        (top+short)/2+(-(1/2:ℝ)*(top-(j:ℝ)-(x.1:ℝ)))+(-(1/2:ℝ)*(short-(j:ℝ))) := by ring
    rw [expEq,dyad_add,dyad_add]
    ring
  rw [rewrite_sum]
  have aMoment0 (k : ℕ) : 0 ≤ areaMoment longBins near area k := by
    unfold areaMoment lossWeight
    exact add_nonneg (sum_nonneg (fun l _ => mul_nonneg (n0 k l) (dyad_pos _).le))
      (mul_nonneg (mul_nonneg (a0 k) (dyad_pos _).le) geometric_nonneg)
  exact mul_le_mul_of_nonneg_left
    (deficit_sum J (A:=short) (t:=1/2) (by norm_num) shortBins jcap
      (areaMoment longBins near area) aMoment0 (mul_nonneg s0 geometric_nonneg) inner
      (fun j _ => per j)) (dyad_pos _).le

#print axioms crossed_two_loss

end
end OppermannP2.JointPivotLossMoment1077
