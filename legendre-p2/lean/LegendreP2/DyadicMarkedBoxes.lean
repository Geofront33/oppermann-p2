module

public import LegendreP2.DyadicMarkedExpansion
public import LegendreP2.DyadicPrimeDensity

@[expose] public section

namespace LegendreP2.DyadicBlockMachine
open Finset BlockSieve Rosser
open scoped Classical
noncomputable section

def modulusBox (ss : List Rosser.SieveStep) (j r : ℕ) :=
  (moduli ss true j).filter (fun d=>2^r≤d ∧ d<2*2^r)

private theorem box_axes {ss : List SieveStep} {j r d : ℕ} (hd : d∈modulusBox ss j r) :
    0<d ∧ d≤2*2^r := by
  obtain ⟨_,a,b⟩:=mem_filter.mp hd
  exact ⟨lt_of_lt_of_le (by positivity : 0<(2:ℕ)^r) a,b.le⟩

theorem smooth_box_abs (theta : DyadicPrimeMass.Theta4) {ss : List SieveStep}
    (sorted : ss.Pairwise (fun a b=>b.score≤a.score)) (nd : (ss.map SieveStep.prime).Nodup)
    (pr : ∀s∈ss,s.prime.Prime) {z : ℝ} (hz : 0≤z)
    (below : ∀s∈ss,(s.prime:ℝ)≤z)
    (score : ∀s∈ss,(s.prime:ℝ)≤(2:ℝ)^((s.score:ℝ)/4))
    {j r : ℕ} (col : Fin 7)
    (smooth : min z ((2:ℝ)^((j:ℝ)/12))≤((2:ℝ)^r)^((DyadicAxisDensity.exponent col:ℝ)/300)) :
    ∑d∈modulusBox ss j r,|modulusSign d| ≤
      DyadicAxisDensity.axisPPM r col/1000000*(2:ℝ)^r := by
  have h:=upper_axis_bound theta sorted nd pr hz below score (s:=1) (by decide)
    col smooth (modulusBox ss j r) modulusSign (fun d _=>(abs_modulusSign d).le)
    (fun d hd=>mem_moduli.mp (mem_filter.mp hd).1) (fun _ _=>one_dvd _)
    (fun d hd=>by simpa only [Nat.div_one] using (mem_filter.mp hd).2)
  simpa only [abs_modulusSign,modulusSign_sq] using h

theorem squarefree_box_abs {ss : List SieveStep}
    (sorted : ss.Pairwise (fun a b=>b.score≤a.score)) (nd : (ss.map SieveStep.prime).Nodup)
    (pr : ∀s∈ss,s.prime.Prime) {z : ℝ} (below : ∀s∈ss,(s.prime:ℝ)≤z)
    (score : ∀s∈ss,(s.prime:ℝ)≤(2:ℝ)^((s.score:ℝ)/4)) (j r : ℕ) :
    ∑d∈modulusBox ss j r,|modulusSign d| ≤
      DyadicAxisDensity.squarefreePPM r/1000000*(2:ℝ)^r := by
  have sub : modulusBox ss j r ⊆ (Ico (2^r) (2*2^r)).filter Squarefree := by
    intro d hd
    obtain ⟨m,rg⟩:=mem_filter.mp hd
    obtain ⟨xs,hxs,eq⟩:=mem_moduli.mp m
    exact mem_filter.mpr ⟨mem_Ico.mpr rg,eq ▸ (upper_modulus sorted nd pr below score hxs).1⟩
  simp only [abs_modulusSign,sum_const,nsmul_eq_mul,mul_one]
  apply le_trans _ (DyadicAxisDensity.squarefree_ppm r)
  exact_mod_cast card_le_card sub

theorem mark_subset_bit {i lo hi : ℕ} (big : 4<4*i) (l : 4*i≤lo) (u : hi≤4*(i+1)) :
    prefixPrimes hi \ prefixPrimes lo ⊆ DyadicPrimeMass.block (4*i) (4*(i+1)) := by
  have mono (a b : ℕ) (h : a≤b) : DyadicPrimeMass.boundary a≤DyadicPrimeMass.boundary b := by
    unfold DyadicPrimeMass.boundary
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by gcongr)
  intro p h
  obtain ⟨mem,out⟩ := mem_sdiff.mp h
  rw [cutoff_prefix,DyadicMass.mem_primesBelow] at mem out
  have low : DyadicPrimeMass.boundary lo≤p := le_of_not_gt (fun a=>out ⟨mem.1,a⟩)
  exact (DyadicPrimeMass.mem_block big (by omega)).mpr
    ⟨mem.1,(mono _ _ l).trans low,mem.2.trans_le (mono _ _ u)⟩

private theorem boundary_four (i : ℕ) : DyadicPrimeMass.boundary (4*i)=(2:ℝ)^i := by
  unfold DyadicPrimeMass.boundary
  push_cast
  rw [show 4*(i:ℝ)/4=i by ring,Real.rpow_natCast]

theorem direct_mark_rectangle (theta : DyadicPrimeMass.Theta4) {n i r j lo hi : ℕ}
    (hn : 0<n) (cut : 26≤(0.69:ℝ)*i) (l : 4*i≤lo) (u : hi≤4*(i+1))
    (ss : List SieveStep) (w : ℕ→ℝ) {weight rho A : ℝ}
    (ww : 0≤weight) (bound : ∀p∈prefixPrimes hi \ prefixPrimes lo,|w p|≤weight)
    (dm : ∑d∈modulusBox ss j r,|modulusSign d|≤rho*(2:ℝ)^r)
    (apos : 0<A) (length : (99:ℝ)/100*A≤n) :
    |rectangle n (prefixPrimes hi \ prefixPrimes lo) (modulusBox ss j r) w modulusSign| / A ≤
      (weight*(1.001/(0.69*i))*rho) * min ((2:ℝ)^(i+r)/A) (100/99*((2:ℝ)^(i+r)/A)^2) := by
  let P:=prefixPrimes hi \ prefixPrimes lo
  let D:=modulusBox ss j r
  have big : 4<4*i := by
    by_contra! small
    have e : (i:ℝ)≤1 := by exact_mod_cast (show i≤1 by omega)
    linarith
  have sub:=mark_subset_bit big l u
  have axes (p : ℕ) (h : p∈P) : 0<p ∧ p≤2*2^i := by
    obtain ⟨pr,_,b⟩ := (DyadicPrimeMass.mem_block big (by omega)).mp (sub h)
    rw [boundary_four,pow_succ,mul_comm] at b
    exact ⟨pr.pos,by exact_mod_cast b.le⟩
  have pc : (P.card:ℝ)≤1.001*(2:ℝ)^i/(0.69*i) :=
    (by exact_mod_cast card_le_card sub : (P.card:ℝ)≤_).trans (DyadicPrimeMass.full_box_density theta cut)
  have pm : ∑p∈P,|w p|≤weight*(1.001/(0.69*i))*(2:ℝ)^i := calc
    _ ≤ ∑_p∈P,weight := sum_le_sum bound
    _ = (P.card:ℝ)*weight := by simp
    _ ≤ _ := (mul_le_mul_of_nonneg_right pc ww).trans_eq (by ring)
  have h := rectangle_direct (u:=2^i) (v:=2^r) hn P D w modulusSign axes (fun _ h=>box_axes h)
  have hr := sum_nonneg (s:=D) (fun d _=>abs_nonneg (modulusSign d))
  have hm := mul_le_mul pm dm hr (le_trans (sum_nonneg (fun p _=>abs_nonneg (w p))) pm)
  have mpos : 0≤min 1 (((2^i:ℕ):ℝ)*(2^r:ℕ)/n) := le_min zero_le_one (by positivity)
  have rr : 0≤rho := nonneg_of_mul_nonneg_left (hr.trans dm) (by positivity : 0<(2:ℝ)^r)
  have np : (0:ℝ)<n := by exact_mod_cast hn
  have cpos : 0≤weight*(1.001/(0.69*i))*rho := by positivity
  have tmp := h.trans (mul_le_mul_of_nonneg_right hm mpos)
  push_cast at tmp
  let d:=(2:ℝ)^(i+r)
  let c:=weight*(1.001/(0.69*i))*rho
  have t : |rectangle n P D w modulusSign|≤(c*d)*min 1 (d/n) := by
    dsimp [c,d]
    rw [pow_add]
    apply tmp.trans_eq
    congr 1; ring
  change |rectangle n P D w modulusSign|/A≤c*min (d/A) (100/99*(d/A)^2)
  rw [mul_min_of_nonneg _ _ cpos]
  have cd : 0≤c*d := mul_nonneg cpos (by dsimp [d]; positivity)
  refine le_min ((div_le_div_of_nonneg_right (t.trans (mul_le_of_le_one_right cd (min_le_left ..))) apos.le).trans_eq (by ring)) ?_
  have q := t.trans (mul_le_mul_of_nonneg_left (min_le_right 1 (d/n)) cd)
  have dn : d/(n:ℝ)≤100/99*(d/A) := by
    apply (div_le_iff₀ np).mpr
    field_simp [apos.ne']
    nlinarith only [mul_le_mul_of_nonneg_left length (show 0≤d by dsimp [d];positivity)]
  have q' := q.trans (mul_le_mul_of_nonneg_left dn cd)
  exact (div_le_div_of_nonneg_right q' apos.le).trans_eq (by ring)

end
end LegendreP2.DyadicBlockMachine
