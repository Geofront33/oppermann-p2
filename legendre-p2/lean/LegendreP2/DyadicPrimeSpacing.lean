module

public import LegendreP2.DyadicSpacing

@[expose] public section

namespace LegendreP2.DyadicSpacing
open Finset ExceptionalMean
noncomputable section

def initial (D : Finset ℕ) (j : ℕ) := D.filter (fun v=>v≤j)

private theorem integer_count {D : Finset ℕ} (pos : ∀v∈D,1≤v) (j : ℕ) :
    (initial D j).card≤j := by
  have sub : initial D j⊆Icc 1 j := fun v hv=>mem_Icc.mpr ⟨pos v (mem_filter.mp hv).1,(mem_filter.mp hv).2⟩
  simpa using card_le_card sub

private theorem prime_count (bt : BrunTitchmarsh) {D : Finset ℕ} {u j : ℕ}
    (hu : 0<u) (hj : 1<j) (pos : ∀v∈D,0<v) (prime : ∀v∈D,(u+v).Prime) :
    ((initial D j).card:ℝ)≤2*j/Real.log j := by
  let F:ℕ→ℕ:=fun v=>u+v
  have sub : (initial D j).image F⊆intervalPrimes (u:ℝ) (u+j) := by
    intro p hp
    obtain ⟨v,hv,rfl⟩:=mem_image.mp hp
    obtain ⟨mem,lim⟩:=mem_filter.mp hv
    apply (mem_intervalPrimes (Nat.cast_nonneg _) (by positivity) _).mpr
    dsimp [F];push_cast
    exact ⟨prime v mem,lt_add_of_pos_right _ (Nat.cast_pos.mpr (pos v mem)),add_le_add_right (Nat.cast_le.mpr lim) _⟩
  have c:=card_le_card sub
  rw [card_image_of_injective _ (fun _ _ h=>Nat.add_left_cancel h)] at c
  exact (by exact_mod_cast c : (↑(initial D j).card:ℝ)≤↑(intervalPrimes (u:ℝ) (u+j)).card).trans
    (bt _ _ (Nat.cast_pos.mpr hu) (by exact_mod_cast hj))

private theorem peak {x : ℝ} (hx : 0≤x) (upper : x≤1) : (1-x)*Real.sqrt x≤0.385 := by
  have z:0≤(1-3*x)^2*(4-3*x) := mul_nonneg (sq_nonneg _) (by linarith)
  have idn : 27*((1-x)*Real.sqrt x)^2=4-(1-3*x)^2*(4-3*x) := by rw [mul_pow,Real.sq_sqrt hx];ring
  by_contra! e
  nlinarith only [idn,z,mul_self_lt_mul_self (by norm_num : (0:ℝ)≤0.385) e]

theorem prime_positive (bt : BrunTitchmarsh) {R u : ℕ} (hR : 1<R) (hu : 0<u)
    (B : Finset ℕ) (prime : ∀p∈B,p.Prime) :
    (∑v∈gaps B u R,positive R v) ≤ R*(0.385*min 1 (2/Real.log R)) := by
  let D:=gaps B u R
  have rr : 0<(R:ℝ) := Nat.cast_pos.mpr (by omega)
  have good (v : ℕ) (hv : v∈D) : 1≤v ∧ v<R ∧ (u+v).Prime := by
    obtain ⟨hl,m⟩:=mem_filter.mp hv
    exact ⟨(mem_Ico.mp hl).1,(mem_Ico.mp hl).2,prime _ m⟩
  have eq : initial D R=D := filter_true_of_mem (fun v mem=>(good v mem).2.1.le)
  have pc := prime_count bt hu hR (fun v h=>(good v h).1) (fun v h=>(good v h).2.2)
  have ic := integer_count (fun v h=>(good v h).1) R
  rw [eq] at pc ic
  have en (v : ℕ) (hv : v∈D) : positive R v≤0.385 :=
    peak (by positivity) ((div_le_one rr).mpr (by exact_mod_cast (good v hv).2.1.le))
  have hs : (∑v∈D,positive R v)≤D.card*(0.385:ℝ) := by simpa using sum_le_sum en
  apply hs.trans
  by_cases h : (1:ℝ)≤2/Real.log R
  · rw [min_eq_left h]; nlinarith only [show (D.card:ℝ)≤R by exact_mod_cast ic]
  · rw [min_eq_right (le_of_not_ge h)]
    simp only [div_eq_mul_inv] at pc ⊢
    linarith only [pc]

/-- Finite summation by parts on integer gap lengths, with an explicit
right endpoint. The positive differences of the reciprocal square root are
bounded by successive square-root differences in the next estimate. -/
private theorem abel (D : Finset ℕ) {R : ℕ} (f : ℕ→ℝ) (good : ∀v∈D,1≤v ∧ v≤R) :
    ∑v∈D,f v=D.card*f R+∑j∈Ico 1 R,(initial D j).card*(f j-f (j+1)) := by
  have each (v : ℕ) (hv : v∈D) : f v=f R+
      ∑j∈Ico 1 R,if v≤j then f j-f (j+1) else 0 := by
    rw [←sum_filter]
    have setEq : (Ico 1 R).filter (fun j=>v≤j)=Ico v R := by
      ext j;simp only [mem_filter,mem_Ico];have o:=good v hv;omega
    rw [setEq]
    have t:=sum_Ico_sub f (good v hv).2
    have opp : (∑j∈Ico v R,(f j-f (j+1))) = -(∑j∈Ico v R,(f (j+1)-f j)) := by rw [←sum_neg_distrib];simp
    rw [opp,t];ring
  calc
    ∑v∈D,f v = ∑v∈D,(f R+∑j∈Ico 1 R,if v≤j then f j-f (j+1) else 0) := sum_congr rfl each
    _ = _ := by
      rw [sum_add_distrib,sum_comm (s:=D),sum_const,nsmul_eq_mul]
      congr 1
      apply sum_congr rfl;intro j hj
      rw [←sum_filter,sum_const,nsmul_eq_mul];rfl

private def delta (j : ℕ) := Real.sqrt ((j+1:ℕ):ℝ)-Real.sqrt j

private theorem delta_nonneg (j : ℕ) : 0≤delta j :=
  sub_nonneg.mpr (Real.sqrt_le_sqrt (by exact_mod_cast j.le_succ))

private theorem diff_cost {j : ℕ} (hj : 0<j) :
    0≤(Real.sqrt (j:ℝ))⁻¹-(Real.sqrt ((j+1:ℕ):ℝ))⁻¹ ∧
    j*((Real.sqrt (j:ℝ))⁻¹-(Real.sqrt ((j+1:ℕ):ℝ))⁻¹)≤delta j := by
  let x:=Real.sqrt (j:ℝ)
  let y:=Real.sqrt ((j+1:ℕ):ℝ)
  have xp : 0<x:=Real.sqrt_pos.mpr (Nat.cast_pos.mpr hj)
  have yp : 0<y:=Real.sqrt_pos.mpr (by positivity)
  have xy : x≤y:=Real.sqrt_le_sqrt (by exact_mod_cast j.le_succ)
  have xs : x^2=j := Real.sq_sqrt (Nat.cast_nonneg _)
  change 0≤x⁻¹-y⁻¹ ∧ (j:ℝ)*(x⁻¹-y⁻¹)≤y-x
  refine ⟨sub_nonneg.mpr (inv_anti₀ xp xy),?_⟩
  rw [←xs]
  apply (mul_le_mul_iff_of_pos_right (mul_pos xp yp)).mp
  field_simp
  nlinarith only [sq_nonneg (y-x),mul_nonneg xp.le (sq_nonneg (y-x))]

theorem prime_negative (bt : BrunTitchmarsh) {R u : ℕ} (hR : 1<R) (hu : 0<u)
    (B : Finset ℕ) (prime : ∀p∈B,p.Prime) :
    (∑v∈gaps B u R,negative R v) ≤ Real.sqrt R*((R:ℝ)^(-(1/8):ℝ)+16/(3*Real.log R)) := by
  let D:=gaps B u R
  let r:ℝ:=R
  let t:=r^(3/4:ℝ)
  let N:=⌈t⌉₊
  let A:=8/(3*Real.log r)
  let f (j : ℕ) := (Real.sqrt (j:ℝ))⁻¹
  let loss (j : ℕ) := ((initial D j).card:ℝ)*(f j-f (j+1))
  have r1 : 1<r := by dsimp [r];exact_mod_cast hR
  have rp : 0<r := by linarith
  have logp := Real.log_pos r1
  have t1 : 1<t := Real.one_lt_rpow r1 (by norm_num)
  have tr : t≤r := by
    calc t ≤ r^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le r1.le (by norm_num)
         _ = r := Real.rpow_one _
  have nt : t≤(N:ℝ):=Nat.le_ceil _
  have n1 : 1≤N := by
    have high : (1:ℝ)<N := t1.trans_le nt
    exact (show 1<N by exact_mod_cast high).le
  have nr : N≤R:=Nat.ceil_le.mpr tr
  have ap : 0≤A := div_nonneg (by norm_num) (by positivity)
  have good (v : ℕ) (hv : v∈D) : 1≤v ∧ v<R ∧ (u+v).Prime := by
    obtain ⟨hl,m⟩:=mem_filter.mp hv
    exact ⟨(mem_Ico.mp hl).1,(mem_Ico.mp hl).2,prime _ m⟩
  have cnt (j : ℕ) (hj : N≤j) : ((initial D j).card:ℝ)≤A*j := by
    have tj:t≤(j:ℝ):=nt.trans (by exact_mod_cast hj)
    have jp:(1:ℝ)<j:=t1.trans_le tj
    have logj:=Real.log_le_log (by linarith : 0<t) tj
    rw [show Real.log t=(3/4)*Real.log r from Real.log_rpow rp _] at logj
    apply (prime_count bt hu (by exact_mod_cast jp : 1<j) (fun v h=>(good v h).1) (fun v h=>(good v h).2.2)).trans
    unfold A
    rw [div_le_iff₀ (Real.log_pos jp)]
    field_simp
    nlinarith only [logj,mul_le_mul_of_nonneg_right logj (Nat.cast_nonneg j)]
  have endset : initial D R=D := filter_true_of_mem (fun v hv=>(good v hv).2.1.le)
  have endfee : (D.card:ℝ)*f R≤A*Real.sqrt r := by
    have hh:=cnt R nr
    rw [endset] at hh
    have bound:=mul_le_mul_of_nonneg_right hh (by dsimp [f];positivity : 0≤f R)
    have sp:=Real.sqrt_pos.mpr rp
    apply bound.trans_eq
    change A*r*(Real.sqrt r)⁻¹=A*Real.sqrt r
    have eq:r*(Real.sqrt r)⁻¹=Real.sqrt r := by rw [←div_eq_mul_inv,div_eq_iff sp.ne',←sq,Real.sq_sqrt rp.le]
    rw [mul_assoc,eq]
  have early (j : ℕ) (hj : j∈Ico 1 N) : loss j≤delta j := by
    have diff:=diff_cost (mem_Ico.mp hj).1
    apply le_trans _ diff.2
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast integer_count (fun v h=>(good v h).1) j) diff.1
  have late (j : ℕ) (hj : j∈Ico N R) : loss j≤A*delta j := by
    have diff:=diff_cost (by have h:=mem_Ico.mp hj;omega : 0<j)
    have prod:=mul_le_mul_of_nonneg_right (cnt j (mem_Ico.mp hj).1) diff.1
    exact prod.trans (by rw [mul_assoc];exact mul_le_mul_of_nonneg_left diff.2 ap)
  have fee : (∑j∈Ico 1 R,loss j)≤Real.sqrt t+A*Real.sqrt r := by
    rw [←sum_Ico_consecutive loss n1 nr]
    apply (add_le_add (sum_le_sum early) (sum_le_sum late)).trans
    rw [←mul_sum]
    have ze (a b : ℕ) (hab : a≤b) : (∑j∈Ico a b,delta j)=Real.sqrt b-Real.sqrt a :=
      sum_Ico_sub (fun k=>Real.sqrt (k:ℝ)) hab
    rw [ze 1 N n1,ze N R nr,Nat.cast_one,Real.sqrt_one]
    apply add_le_add _ (mul_le_mul_of_nonneg_left (sub_le_self _ (Real.sqrt_nonneg _)) ap)
    have up : (N:ℝ)<t+1 := Nat.ceil_lt_add_one (by linarith)
    have sn:=Real.sqrt_nonneg t
    have bound : Real.sqrt (N:ℝ)≤Real.sqrt t+1 := Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith only [up,sn,Real.sq_sqrt (by linarith : 0≤t)]⟩
    linarith only [bound]
  have neg (v : ℕ) (hv : v∈D) : negative R v≤f v := by
    rw [negative,div_eq_mul_inv]
    simpa only [one_mul,f] using (mul_le_mul_of_nonneg_right (sub_le_self 1 (div_nonneg (Nat.cast_nonneg v) (Nat.cast_nonneg R))) (inv_nonneg.mpr (Real.sqrt_nonneg (v:ℝ))))

  have big := sum_le_sum neg
  rw [abel D f (fun v hv=>⟨(good v hv).1,(good v hv).2.1.le⟩)] at big
  have pw : Real.sqrt t=Real.sqrt r*r^(-(1/8):ℝ) := by
    unfold t;rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,←Real.rpow_mul rp.le,←Real.rpow_add rp];norm_num
  apply big.trans ((add_le_add endfee fee).trans ?_)
  rw [pw]
  dsimp [A,r];ring_nf;exact le_rfl

theorem prime (bt : BrunTitchmarsh) {R u : ℕ} (hR : 1<R) (hu : 0<u)
    (B : Finset ℕ) (pr : ∀p∈B,p.Prime) :
    (∑v∈gaps B u R,positive R v) ≤ R*min (4/15:ℝ) (0.385*min 1 (2/Real.log R)) ∧
    (∑v∈gaps B u R,negative R v) ≤ Real.sqrt R*min (4/3:ℝ) ((R:ℝ)^(-(1/8):ℝ)+16/(3*Real.log R)) := by
  rw [mul_min_of_nonneg _ _ (Nat.cast_nonneg R),mul_min_of_nonneg _ _ (Real.sqrt_nonneg _)]
  have base:=ordinary hR.le B u
  exact ⟨le_min base.1 (prime_positive bt hR hu B pr),le_min base.2 (prime_negative bt hR hu B pr)⟩

end
end LegendreP2.DyadicSpacing
