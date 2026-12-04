module

public import LegendreP2.GreavesGroups
public import LegendreP2.MarkBuckets
public import LegendreP2.DyadicPrimeMass

@[expose] public section

namespace LegendreP2.Greaves.Analytic
open Finset Cutpoints MarkBuckets FiniteSieve FiniteTriangle
noncomputable section

def error (Q a : ℕ) := Elementary.up (Q*400000*128^3) ((69*a)^3)
def low (Q a b : ℕ) := Q*(b-a)/a-Elementary.up (Q*(b-a)^2) (2*a^2)-error Q a
def high (Q a b : ℕ) := Elementary.up (Q*(b-a)) a+error Q a
def least (a : ℕ) := 2^min 40 (a/128)
def group (Q top a b : ℕ) : Group :=
  let v := Elementary.enclose Q (least a) (low Q a b) (high Q a b)
  ⟨b,top/b+1,fun j=>(v j).1,fun j=>(v j).2⟩

private theorem edge_mon {a b : ℕ} (ab : a≤b) : edge a≤edge b :=
  Real.rpow_le_rpow_of_exponent_le (by norm_num) (div_le_div_of_nonneg_right (by exact_mod_cast ab) (by norm_num))

private theorem floor_bound (m n : ℕ) (h : 0<n) : ((m/n:ℕ):ℝ)≤(m:ℝ)/n := by
  apply (le_div_iff₀ (by exact_mod_cast h)).mpr
  exact_mod_cast Nat.div_mul_le_self m n

private theorem error_bound (Q : ℕ) {a : ℕ} (ha : 0<a) :
    (Q:ℝ)*((2/5:ℝ)/(Real.log (edge a))^3) ≤ error Q a := by
  have p : 0<(a:ℝ) := by exact_mod_cast ha
  have logpos : (69:ℝ)*a/(100*128)≤Real.log (edge a) := by
    rw [edge,Real.log_rpow (by norm_num)]
    nlinarith only [mul_nonneg p.le (show (0:ℝ)≤Real.log 2-0.69 by linarith [Real.log_two_gt_d9])]
  have cmp := div_le_div_of_nonneg_left (by norm_num : 0≤(2/5:ℝ))
    (by positivity : 0<((69:ℝ)*a/(100*128))^3) (pow_le_pow_left₀ (by positivity) logpos 3)
  apply (mul_le_mul_of_nonneg_left cmp (Nat.cast_nonneg Q)).trans
  have ceil := up_real (Q*400000*128^3) ((69*a)^3) (by positivity)
  push_cast at ceil
  apply le_trans _ ceil
  apply le_of_eq;ring

theorem mass_bounds {C : ℝ} (hd : Dusart56 C) (Q : ℕ) {a b : ℕ} (ha : 2816≤a) (ab : a≤b) :
    (low Q a b:ℝ) ≤ Q*∑p∈bucket a b,(p:ℝ)⁻¹ ∧
      (Q:ℝ)*(∑p∈bucket a b,(p:ℝ)⁻¹)≤high Q a b := by
  have ap : 0<a := by omega
  have ar : 0<(a:ℝ) := by exact_mod_cast ap
  have br : 0<(b:ℝ) := by exact_mod_cast (by omega : 0<b)
  have base : (2278383:ℝ)≤edge (2816:ℕ) := by
    norm_num [edge,show (2816:ℝ)/128=(22:ℕ) by norm_num,Real.rpow_natCast]
  have bd := abs_le.mp (PrimeMass.uniform_error hd ar (by exact_mod_cast ab : (a:ℝ)≤b) (base.trans (edge_mon ha)))
  have sum : (∑p∈bucket a b,(p:ℝ)⁻¹)=cumulative ⌊edge b⌋₊-cumulative ⌊edge a⌋₊ := by
    rw [bucket_eq _ _ (by omega) (by omega),←PrimeMass.bin_eq (Nat.floor_mono (edge_mon ab))]
    simp [one_div]
  let g := b-a
  have gr : (g:ℝ)=(b:ℝ)-a := Nat.cast_sub ab
  have lr : Real.log b-Real.log a=Real.log (1+g/a) := by
    rw [←Real.log_div br.ne' ar.ne',gr];congr 1;field_simp;ring
  have xnn := div_nonneg (Nat.cast_nonneg (α:=ℝ) g) ar.le
  have l1 := (DyadicPrimeMass.log_bounds xnn).1
  have u1 := Real.log_le_sub_one_of_pos (show 0<(1+(g:ℝ)/a) by linarith)
  rw [lr,←sum] at bd
  let S := ∑p∈bucket a b,(p:ℝ)⁻¹
  have q := Nat.cast_nonneg (α:=ℝ) Q
  have ll : (Q:ℝ)*(g/a-((g:ℝ)/a)^2/2) - Q*((2/5)/(Real.log (edge a))^3)≤Q*S :=
    by dsimp [S];nlinarith only [mul_le_mul_of_nonneg_left l1 q,mul_le_mul_of_nonneg_left bd.1 q]
  have uu : (Q:ℝ)*g/a ≤ (Elementary.up (Q*g) a:ℝ) := by simpa using up_real (Q*g) a ap
  have uh : (Q:ℝ)*S≤Q*g/a+Q*((2/5)/(Real.log (edge a))^3) := by
    dsimp [S];rw [mul_div_assoc];nlinarith only [mul_le_mul_of_nonneg_left u1 q,mul_le_mul_of_nonneg_left bd.2 q]
  have er := error_bound Q ap
  have fl := floor_bound (Q*g) a ap
  have ce := up_real (Q*g^2) (2*a^2) (by positivity)
  push_cast at fl ce
  have lower : ((Q*g/a:ℕ):ℝ)-(Elementary.up (Q*g^2) (2*a^2):ℝ)-error Q a≤Q*S := by
    ring_nf at ll fl ce er ⊢
    linarith only [ll,fl,ce,er]
  have sn : 0≤(Q:ℝ)*S := mul_nonneg q (sum_nonneg fun _ _=>by positivity)
  constructor
  · change ((Q*g/a-Elementary.up (Q*g^2) (2*a^2)-error Q a:ℕ):ℝ)≤Q*S
    rw [Nat.sub_sub]
    by_cases le : Elementary.up (Q*g^2) (2*a^2)+error Q a≤Q*g/a
    · rw [Nat.cast_sub le,Nat.cast_add];linarith only [lower]
    · simpa [Nat.sub_eq_zero_of_le (by omega : Q*g/a≤Elementary.up (Q*g^2) (2*a^2)+error Q a)] using sn
  · unfold high;push_cast;exact uh.trans (add_le_add uu er)

theorem certificate {C : ℝ} (hd : Dusart56 C) {Q top a b : ℕ} (hq : 0<Q) (ha : 2816≤a) (ab : a≤b) :
    GroupCertificate Q top (bucket a b) (group Q top a b) 1 := by
  have bp : 0<b := by omega
  have X : 0<least a := by unfold least;positivity
  have size : (least a:ℝ)≤edge a := by
    change ((2^min 40 (a/128):ℕ):ℝ)≤(2:ℝ)^((a:ℝ)/128)
    push_cast;rw [←Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      ((Nat.cast_le.mpr (min_le_right _ _)).trans (by simpa using floor_bound a 128 (by decide)))
  have bounds := mass_bounds hd Q ha ab
  refine ⟨bp,?_,?_,?_,?_⟩
  · intro impossible; change (top/b+1)*b≤top at impossible
    exact False.elim ((Nat.lt_mul_div_succ top bp).not_ge (by simpa [Nat.mul_comm] using impossible))
  · intro p hp;exact (mem_filter.mp hp).2.1
  · intro p hp;exact (scored_iff p b).mpr (mem_filter.mp hp).2.2.2.le
  · intro i _
    simpa [group] using Elementary.reciprocal_enclose (bucket a b) hq X
      (fun p hp => Nat.cast_le.mp (size.trans (mem_filter.mp hp).2.2.1)) bounds.1 bounds.2 i

end
end LegendreP2.Greaves.Analytic
