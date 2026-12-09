import OccupiedNarrowBandEnergy
import ShiftedIdentityMoments
import TailHeight
import Batteries.Tactic.OpenPrivate

namespace OppermannP2.PositiveNarrowRay

open Finset Real
open EulerScoreLaw (delta)
open PrefixCrossedMomentsAudit (dyad)
open ScoreSieveDyadicFrequencyExperiment (geometric_budget)
open LegendreP2.DyadicPrimeMass (Theta4)
open TentTailCount (logReference)
open TailHeight (height2 height2_log)
open private dyad_add dyad_pos from OppermannP2.Analytic.HeadTail.PrefixCrossedMomentsAudit

noncomputable section

local notation "G" => PrefixCrossedMomentsAudit.G

def shortLoss (h : ℝ) (j : ℕ) : ℝ := (0.1584:ℝ)*h-j

def anchorOrdinaryTop (k : ℕ) : ℝ := (0.0528:ℝ)+((k:ℝ)+1)/1230

def anchorOrdinaryBottom (k : ℕ) : ℝ :=
  (0.0528:ℝ)-((k:ℝ)+1)/1230-EulerScoreLaw.delta/(1230*log 2)

def anchorLongStart (k : ℕ) : ℝ := (0.3916:ℝ)+min ((k:ℝ)-16) 0/1230

/-- A fixed short-deficit bin gives a height-independent lower band
edge, an upper logarithmic ratio, and a fixed long-axis floor. -/
theorem anchor_geometry {h : ℝ} {i j k : ℕ} (height : 1230 ≤ h)
    (kmax : k < 42) (bin : (k:ℝ) ≤ shortLoss h j)
    (bin' : shortLoss h j < (k:ℝ)+1)
    (longNear : (0.55:ℝ)*h-j-i ≤ 16) :
    let L := h*log 2
    let a := (0.0528*h-shortLoss h j)*log 2-EulerScoreLaw.delta
    let z := (0.0528*h+shortLoss h j)*log 2
    0.124*h < (j:ℝ) ∧ 12 < anchorOrdinaryBottom k*(1230*log 2) ∧
      anchorOrdinaryBottom k*L ≤ a ∧ a ≤ z ∧ z ≤ anchorOrdinaryTop k*L ∧
      anchorLongStart k*L ≤ (i:ℝ)*log 2 := by
  intro L a z
  have k0 : (0:ℝ) ≤ k := Nat.cast_nonneg _
  have k42 : (k:ℝ)+1 ≤ 42 := by exact_mod_cast (show k+1 ≤ 42 by omega)
  have L2 : 0 < log (2:ℝ) := log_pos (by norm_num)
  have floor : shortLoss h j ≤ ((k:ℝ)+1)/1230*h := by
    apply bin'.le.trans
    have a := mul_le_mul_of_nonneg_left height (show 0 ≤ ((k:ℝ)+1)/1230 by positivity)
    linarith only [a]
  have loF : 0 ≤ shortLoss h j := k0.trans bin
  have short : 0.124*h < (j:ℝ) := by
    unfold shortLoss at bin'
    linarith only [height,k42,bin']
  have a12 : 12 < anchorOrdinaryBottom k*(1230*log 2) := by
    unfold anchorOrdinaryBottom
    push_cast
    have lg : (0.6931:ℝ) ≤ log 2 := by linarith only [Real.log_two_gt_d9]
    have l := mul_le_mul_of_nonneg_right lg (show 0 ≤ 0.0528*1230-((k:ℝ)+1) by linarith only [k42])
    have eq : (0.0528-((k:ℝ)+1)/1230-delta/(1230*log 2))*(1230*log 2) =
        (0.0528*1230-((k:ℝ)+1))*log 2-delta := by
      field_simp [L2.ne'] <;> ring
    rw [eq]
    norm_num [EulerScoreLaw.delta] at *
    nlinarith only [l,k42]
  have lossδ : EulerScoreLaw.delta ≤ EulerScoreLaw.delta/(1230*log 2)*L := by
    have largeL := mul_le_mul_of_nonneg_right height L2.le
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ (by positivity : 0 < 1230*log (2:ℝ))).mpr
      (mul_le_mul_of_nonneg_left largeL (by norm_num [EulerScoreLaw.delta]))
  have aw : anchorOrdinaryBottom k*L ≤ a := by
    dsimp [a,L,anchorOrdinaryBottom]
    push_cast
    have c := mul_le_mul_of_nonneg_right floor L2.le
    dsimp [L] at lossδ
    linarith only [c,lossδ]
  have az : a ≤ z := by
    dsimp [a,z]
    linarith only [mul_nonneg loF L2.le,show 0 ≤ delta by norm_num [delta]]
  have zw : z ≤ anchorOrdinaryTop k*L := by
    dsimp [z,L,anchorOrdinaryTop]
    push_cast
    have c := mul_le_mul_of_nonneg_right floor L2.le
    linarith only [c]
  have ilow : anchorLongStart k*h ≤ (i:ℝ) := by
    have phase : (0.3916:ℝ)*h+(k:ℝ)-16 ≤ i := by
      unfold shortLoss at bin
      linarith only [bin,longNear]
    unfold anchorLongStart
    by_cases c : (k:ℝ) ≤ 16
    · rw [min_eq_left (sub_nonpos.mpr c)]
      have r := mul_le_mul_of_nonpos_left height (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr c)
        (by norm_num : (0:ℝ) ≤ 1230))
      linarith only [r,phase]
    · rw [min_eq_right (sub_nonneg.mpr (le_of_not_ge c))]
      linarith only [phase,lt_of_not_ge c]
  refine ⟨short,a12,aw,az,zw,?_⟩
  simpa only [L,mul_assoc] using mul_le_mul_of_nonneg_right ilow L2.le

def anchorMass (k : ℕ) : ℝ :=
  let a := anchorOrdinaryBottom k*(1230*log 2)
  log (anchorOrdinaryTop k/anchorOrdinaryBottom k)+
    ExplicitPrimeEstimates.reciprocalRadius a+exp (-a)

/-- Freeze the harmonic mass of the actual occupied prime band at the
single height anchor. The same bin bounds the genuine long-axis lower edge. -/
theorem actual_anchor {n i j k : ℕ} (theta : Theta4) (height : 1230 ≤ height2 n)
    (kmax : k < 42) (bin : (k:ℝ) ≤ shortLoss (height2 n) j)
    (bin' : shortLoss (height2 n) j < (k:ℝ)+1)
    (longNear : (0.55:ℝ)*height2 n-j-i ≤ 16) :
    exp ((31/250:ℝ)*logReference n) < ((2^j:ℕ):ℝ) ∧
    NarrowBandEnergy.harmonic (OccupiedNarrowBandEnergy.band n 0.4444 j) ≤ anchorMass k ∧
    0 < OccupiedNarrowBandEnergy.upperLog n 0.4444 j ∧
    OccupiedNarrowBandEnergy.upperLog n 0.4444 j ≤ anchorOrdinaryTop k*logReference n ∧
    anchorLongStart k*logReference n ≤ log ((2^i:ℕ):ℝ) := by
  obtain ⟨short,a12,aw,az,zw,m⟩ := anchor_geometry height kmax bin bin' longNear
  let a := (0.0528*height2 n-shortLoss (height2 n) j)*log 2-delta
  let z := (0.0528*height2 n+shortLoss (height2 n) j)*log 2
  let A := anchorOrdinaryBottom k
  let Z := anchorOrdinaryTop k
  let L := logReference n
  have L2 : 0 < log (2:ℝ) := log_pos (by norm_num)
  have L0 : 0 < L := by rw [show L = height2 n*log 2 from (height2_log n).symm]
                        exact mul_pos (by linarith only [height]) L2
  have w : A*L ≤ a := by rwa [height2_log] at aw
  have v : z ≤ Z*L := by rwa [height2_log] at zw
  have A0 : 0 < A := pos_of_mul_pos_left (lt_trans (by norm_num) a12) (by positivity)
  have Z0 : 0 ≤ Z := by unfold Z anchorOrdinaryTop; positivity
  have T : A*(1230*log 2) ≤ a := (mul_le_mul_of_nonneg_left
    (by rw [show L=height2 n*log 2 from (height2_log n).symm];
        exact mul_le_mul_of_nonneg_right height L2.le) A0.le).trans w
  have a0 : 0 < a := (lt_trans (by norm_num) a12).trans_le T
  have q : z/a ≤ Z/A := by
    apply (div_le_iff₀ a0).mpr
    calc
      z ≤ Z*L := v
      _ = (Z/A)*(A*L) := by field_simp [A0.ne']
      _ ≤ (Z/A)*a := mul_le_mul_of_nonneg_left w (div_nonneg Z0 A0.le)
  have mass := OccupiedNarrowBandEnergy.band_harmonic_frozen theta
    (show 4 ≤ A*(1230*log 2) by linarith only [a12]) T az q
  have dyadic (u : ℕ) : log ((2^u:ℕ):ℝ) = (u:ℝ)*log 2 := by
    push_cast
    exact log_pow _ _
  have logarithm : logReference n=height2 n*log 2 := (height2_log n).symm
  have edge : OccupiedNarrowBandEnergy.band n 0.4444 j = HeadTailPairDensity.primeBand a z := by
    unfold OccupiedNarrowBandEnergy.band OccupiedNarrowBandEnergy.upperLog
      OccupiedNarrowBandEnergy.deficit OccupiedNarrowBandEnergy.gap
    rw [dyadic,logarithm]
    norm_num [ScoreSieveDyadicBudget.gross,a,z,shortLoss]
    congr 1 <;> ring
  have cap : OccupiedNarrowBandEnergy.upperLog n 0.4444 j = z := by
    unfold OccupiedNarrowBandEnergy.upperLog OccupiedNarrowBandEnergy.deficit OccupiedNarrowBandEnergy.gap
    rw [dyadic,logarithm]
    norm_num [ScoreSieveDyadicBudget.gross,z,shortLoss]
    ring
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [logarithm,←Real.exp_log (show 0 < ((2^j:ℕ):ℝ) by positivity),dyadic]
    exact exp_lt_exp.mpr (by
      convert mul_lt_mul_of_pos_right short L2 using 1 <;> ring)
  · simpa only [edge,anchorMass,A,Z] using mass
  · exact cap.symm ▸ (a0.trans_le az)
  · simpa only [cap] using v
  · simpa only [height2_log,dyadic] using m

private theorem dyad_shift_nat (x : ℝ) (k : ℕ) :
    dyad (-x*(k:ℝ)) = (dyad (-x))^k := by
  unfold dyad
  rw [rpow_mul (by norm_num : (0:ℝ) ≤ 2),rpow_natCast]

/-- One unit interval of the loss contains at most one integer index,
and the remaining boxes are controlled by a geometric series. -/
theorem deficit_sum (S : Finset ℕ) {A t : ℝ} (tp : 0 < t) (K : ℕ)
    (inside : ∀ j∈S,(j:ℝ)≤A) (w : ℕ → ℝ) (w0 : ∀ k,0≤w k)
    {wTail : ℝ} (tail0 : 0 ≤ wTail) (weight : ℕ → ℝ)
    (cap : ∀ j∈S, weight j ≤ if ⌊A-(j:ℝ)⌋₊ < K then w ⌊A-(j:ℝ)⌋₊ else wTail) :
    (∑ j∈S,weight j*dyad (-t*(A-(j:ℝ)))) ≤
      (∑ k∈range K,w k*dyad (-t*(k:ℝ)))+wTail*dyad (-t*K)*G t := by
  let bucket (j : ℕ) := ⌊A-(j:ℝ)⌋₊
  let T := S.image bucket
  let v (k : ℕ) := if k<K then w k else wTail
  have v0 (k) : 0 ≤ v k := by
    unfold v
    split
    · exact w0 k
    · exact tail0
  have inject : Set.InjOn bucket S := by
    intro i hi j hj eq
    have i0 := Nat.floor_le (sub_nonneg.mpr (inside i hi))
    have i1 := Nat.lt_floor_add_one (A-(i:ℝ))
    have j0 := Nat.floor_le (sub_nonneg.mpr (inside j hj))
    have j1 := Nat.lt_floor_add_one (A-(j:ℝ))
    change bucket i=bucket j at eq
    change (bucket i:ℝ) ≤ A-(i:ℝ) at i0
    change A-(i:ℝ) < (bucket i:ℝ)+1 at i1
    change (bucket j:ℝ) ≤ A-(j:ℝ) at j0
    change A-(j:ℝ) < (bucket j:ℝ)+1 at j1
    rw [eq] at i0 i1
    by_contra neq
    rcases lt_or_gt_of_ne neq with low | high
    · have large : (i:ℝ)+1 ≤ j := by exact_mod_cast low
      linarith only [i1,j0,large]
    · have large : (j:ℝ)+1 ≤ i := by exact_mod_cast high
      linarith only [j1,i0,large]
  have grouped : (∑ j∈S,weight j*dyad (-t*(A-(j:ℝ)))) ≤
      ∑ k∈T,v k*dyad (-t*(k:ℝ)) := by
    rw [show T=S.image bucket by rfl,sum_image inject]
    apply sum_le_sum
    intro j hj
    have floor := Nat.floor_le (sub_nonneg.mpr (inside j hj))
    have dy : dyad (-t*(A-(j:ℝ))) ≤ dyad (-t*(bucket j:ℝ)) :=
      rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonpos_left floor (neg_nonpos.mpr tp.le))
    exact mul_le_mul (cap j hj) dy (dyad_pos _).le (v0 _)
  let near := T.filter fun k => k<K
  let far := T.filter fun k => ¬k<K
  have split : (∑ k∈near,v k*dyad (-t*(k:ℝ)))+(∑ k∈far,v k*dyad (-t*(k:ℝ))) =
      ∑ k∈T,v k*dyad (-t*(k:ℝ)) := sum_filter_add_sum_filter_not T (fun k => k<K) _
  rw [←split] at grouped
  have first : (∑ k∈near,v k*dyad (-t*(k:ℝ))) ≤ ∑ k∈range K,w k*dyad (-t*(k:ℝ)) := by
    have eq : (∑ k∈near,v k*dyad (-t*(k:ℝ)))=∑ k∈near,w k*dyad (-t*(k:ℝ)) := by
      apply sum_congr rfl
      intro k hk
      rw [show v k = w k from ite_eq_left (mem_filter.mp hk).2]
    rw [eq]
    exact sum_le_sum_of_subset_of_nonneg (fun _ hk => mem_range.mpr (mem_filter.mp hk).2)
      (fun _ _ _ => mul_nonneg (w0 _) (dyad_pos _).le)
  let shift := far.image fun k => k-K
  have bij : Set.InjOn (fun k : ℕ => k-K) far := by
    intro i hi j hj eq
    change i-K=j-K at eq
    have a := le_of_not_gt (mem_filter.mp hi).2
    have b := le_of_not_gt (mem_filter.mp hj).2
    omega
  have ratio : dyad (-t)<1 := (rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2)
    (show -t<0 by linarith only [tp])).trans_eq (rpow_zero _)
  have geom : (∑ k∈shift,(dyad (-t))^k) ≤ G t := by
    let limit := shift.sup id+1
    have sub : shift ⊆ range limit := fun k hk => mem_range.mpr (Nat.lt_succ_of_le (le_sup (f:=id) hk))
    have h : (∑ k∈shift,(dyad (-t))^k) ≤ ∑ k∈range limit,(dyad (-t))^k :=
      sum_le_sum_of_subset_of_nonneg sub (fun k _ _ => pow_nonneg (dyad_pos (-t)).le k)
    exact h.trans (by simpa [PrefixCrossedMomentsAudit.G,one_div] using (geometric_budget (dyad_pos (-t)).le ratio
      (by norm_num : (0:ℝ) ≤ 1) limit))
  have second : (∑ k∈far,v k*dyad (-t*(k:ℝ))) ≤ wTail*dyad (-t*K)*G t := by
    have eq : (∑ k∈far,v k*dyad (-t*(k:ℝ))) =
        (wTail*dyad (-t*K))*(∑ k∈shift,(dyad (-t))^k) := by
      rw [show shift=far.image (fun k => k-K) by rfl,sum_image bij,mul_sum]
      apply sum_congr rfl
      intro k hk
      have kK : K≤k := le_of_not_gt (mem_filter.mp hk).2
      have out : (k:ℝ)=(K:ℝ)+((k-K:ℕ):ℝ) := by exact_mod_cast (Nat.add_sub_of_le kK).symm
      rw [show v k=wTail from ite_eq_right (mem_filter.mp hk).2,←dyad_shift_nat]
      rw [mul_assoc,←dyad_add]
      rw [show -t*(k:ℝ)= -t*K + -t*((k-K:ℕ):ℝ) by rw [out]; ring]
    rw [eq]
    exact mul_le_mul_of_nonneg_left geom (mul_nonneg tail0 (dyad_pos _).le)
  exact grouped.trans (add_le_add first second)

private theorem half_geometric (m : ℕ) :
    (∑ k∈range m,dyad (-(1/2:ℝ)*(k:ℝ))) ≤ G (1/2) := by
  simp_rw [dyad_shift_nat]
  have ratio : dyad (-(1/2:ℝ)) < 1 := (rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2)
    (by norm_num : (-(1/2:ℝ))<0)).trans_eq (rpow_zero _)
  simpa [PrefixCrossedMomentsAudit.G,one_div] using
    (geometric_budget (dyad_pos _).le ratio (by norm_num : (0:ℝ)≤1) m)

set_option maxHeartbeats 800000 in
/-- The positive crossed moment pays a finite strip near the top short
axis, a geometric long tail inside that strip, and one short tail. -/
theorem crossed_positive (T : Finset (ℕ×ℕ)) {top short : ℝ}
    (valid : ∀ x∈T,(x.2:ℝ) ≤ short ∧ (x.1:ℝ)+x.2 ≤ top) (longBins shortBins : ℕ)
    (density energy : ℕ → ℝ) (d0 : ∀ k,0 ≤ density k) (e0 : ∀ k,0 ≤ energy k)
    (weight : ℕ×ℕ → ℝ)
    (cap : ∀ x∈T, let k := ⌊short-(x.2:ℝ)⌋₊
      weight x ≤ if k<shortBins then
        density k*(if ⌊top-(x.2:ℝ)-(x.1:ℝ)⌋₊ < longBins then energy k else 1) else 1) :
    (∑ x∈T,weight x*dyad ((x.1:ℝ)/2+x.2)) ≤
      dyad ((top+short)/2)*G (1/2)*
        ((∑ k∈range shortBins,density k*(energy k+dyad (-(longBins:ℝ)/2))*dyad (-(k:ℝ)/2))+
          dyad (-(shortBins:ℝ)/2)*G (1/2)) := by
  let J := T.image Prod.snd
  let fibre (j : ℕ) := T.filter fun x => x.2=j
  let I (j : ℕ) := (fibre j).image Prod.fst
  let inner (j : ℕ) := ∑ i∈I j,weight (i,j)*dyad (-(1/2:ℝ)*(top-(j:ℝ)-(i:ℝ)))
  let w (k : ℕ) := G (1/2)*(density k*(energy k+dyad (-(longBins:ℝ)/2)))
  have G0 : 0 ≤ G (1/2) := by
    unfold PrefixCrossedMomentsAudit.G
    have q : dyad (-(1/2:ℝ)) < 1 := (rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2)
      (by norm_num : (-(1/2:ℝ))<0)).trans_eq (rpow_zero _)
    exact inv_nonneg.mpr (sub_nonneg.mpr q.le)
  have w0 (k) : 0 ≤ w k := mul_nonneg G0 (mul_nonneg (d0 k)
    (add_nonneg (e0 k) (dyad_pos (-(longBins:ℝ)/2)).le))
  have member (j i : ℕ) (hi : i∈I j) : (i,j)∈T := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    obtain ⟨inside,same⟩ := mem_filter.mp hx
    simpa only [←same,Prod.eta] using inside
  have jcap (j) (hj : j∈J) : (j:ℝ) ≤ short := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
    exact (valid x hx).1
  have icap (j i : ℕ) (hi : i∈I j) : (i:ℝ) ≤ top-(j:ℝ) :=
    le_sub_iff_add_le.mpr (valid _ (member j i hi)).2
  have per (j) (hj : j∈J) :
      inner j ≤ if ⌊short-(j:ℝ)⌋₊ < shortBins then w ⌊short-(j:ℝ)⌋₊ else G (1/2) := by
    let k := ⌊short-(j:ℝ)⌋₊
    change inner j ≤ if k<shortBins then w k else G (1/2)
    by_cases near : k<shortBins
    · rw [ite_eq_left near]
      have localCap (i) (hi : i∈I j) :
          weight (i,j) ≤ if ⌊(top-(j:ℝ))-(i:ℝ)⌋₊ < longBins then density k*energy k else density k := by
        have h := cap _ (member j i hi)
        dsimp only at h
        change weight (i,j) ≤ if k<shortBins then density k *
          (if ⌊top-(j:ℝ)-(i:ℝ)⌋₊ < longBins then energy k else 1) else 1 at h
        rw [ite_eq_left near] at h
        split_ifs at h ⊢ <;> simpa only [mul_one] using h
      have paid := deficit_sum (I j) (A:=top-(j:ℝ)) (t:=1/2) (by norm_num) longBins
        (icap j) (fun _ => density k*energy k) (fun _ => mul_nonneg (d0 k) (e0 k))
        (wTail:=density k) (d0 k) (fun i=> weight (i,j)) localCap
      have paid' := (mul_le_mul_of_nonneg_left (half_geometric longBins) (mul_nonneg (d0 k) (e0 k)))
      rw [mul_sum] at paid'
      refine paid.trans ((add_le_add paid' le_rfl).trans_eq ?_)
      unfold w
      rw [show -(1/2:ℝ)*(longBins:ℝ) = -(longBins:ℝ)/2 by ring]
      ring
    · rw [ite_eq_right near]
      have localCap (i) (hi : i∈I j) : weight (i,j) ≤ 1 := by
        have h := cap _ (member j i hi)
        dsimp only at h
        change weight (i,j) ≤ if k<shortBins then _ else 1 at h
        rwa [ite_eq_right near] at h
      have paid := deficit_sum (I j) (A:=top-(j:ℝ)) (t:=1/2) (by norm_num) 0
        (icap j) (fun _ => 0) (by simp) (wTail:=1) (by norm_num) (fun i => weight (i,j))
        (fun i hi => by simpa using localCap i hi)
      simpa [inner,dyad] using paid
  have rewrite_sum : (∑ x∈T,weight x*dyad ((x.1:ℝ)/2+x.2)) =
      dyad ((top+short)/2) * ∑ j∈J,inner j*dyad (-(1/2:ℝ)*(short-(j:ℝ))) := by
    let f (x : ℕ×ℕ) := weight x*dyad ((x.1:ℝ)/2+x.2)
    change (∑ x∈T,f x) = _
    have byShort := sum_fiberwise_of_maps_to (s:=T) (t:=J) (g:=Prod.snd)
      (fun x hx => mem_image_of_mem Prod.snd hx) f
    rw [←byShort,mul_sum]
    apply sum_congr rfl
    intro j _
    have inj : Set.InjOn Prod.fst (↑(fibre j) : Set (ℕ×ℕ)) := by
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
  have total := deficit_sum J (A:=short) (t:=1/2) (by norm_num) shortBins
    jcap w w0 G0 inner per
  refine (mul_le_mul_of_nonneg_left total (dyad_pos _).le).trans_eq ?_
  unfold w
  simp_rw [show ∀ k : ℕ, -(1/2:ℝ)*(k:ℝ)= -(k:ℝ)/2 by intro k; ring]
  rw [mul_add,mul_add,mul_sum]
  congr 1
  · rw [mul_sum]
    apply sum_congr rfl
    intro k _
    ring
  · ring

#print axioms anchor_geometry
#print axioms actual_anchor
#print axioms deficit_sum
#print axioms crossed_positive

end
end OppermannP2.PositiveNarrowRay
