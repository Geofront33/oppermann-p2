module

public import LegendreP2.FullScoreGeometrySum
public import LegendreP2.NestedGeometry

@[expose] public section

namespace LegendreP2.FullScore
open Finset Real
noncomputable section
abbrev Cell := ℕ×ℕ
def row (k : Cell) : ℝ:=2^k.1
def col (k : Cell) : ℝ:=2^k.2
def degree (k : Cell) := k.1+k.2
def area (k : Cell) : ℝ:=2^degree k
def scale (X : ℝ) (k : Cell) := boxScale X (area k) (min (row k) (col k)) (max (row k) (col k))

theorem area_eq (k : Cell) : area k=row k*col k:=by simp [area,row,col,degree,pow_add]

/-- Dyadic box conditions supplied by the double-ended support decomposition. -/
structure Footprint (X : ℝ) (K : Finset Cell) : Prop where
  total : ∀k∈K,area k≤X^(11/20:ℝ)
  row_cap : ∀k∈K,row k≤X^(2*(11/20-14/29)+31/250:ℝ)
  col_cap : ∀k∈K,col k≤X^(125/263:ℝ)
  row_area : ∀k∈K,area k*row k≤X^(4*(2*(11/20-14/29))/3+11/20:ℝ)
  col_area : ∀k∈K,area k*col k≤(X^(14/29:ℝ))^2

private def fibre (K : Finset Cell) (f : Cell→ℕ) (d : ℕ) :=
  (K.filter (fun k=>f k=d)).image Prod.fst

private theorem sum_fibres (K : Finset Cell) (f : Cell→ℕ)
    (inj : ∀ x y : Cell,f x=f y→x.1=y.1→x=y) (weight : ℕ→ℕ→ℝ) :
    ∑k∈K,weight (f k) k.1 = ∑d∈K.image f,∑a∈fibre K f d,weight d a := by
  rw [←sum_fiberwise_of_maps_to (fun k => mem_image_of_mem f (s:=K) (a:=k)) (fun k=>weight (f k) k.1)]
  apply sum_congr rfl
  intro d _
  rw [fibre,sum_image]
  · apply sum_congr rfl
    intro k hk
    rw [(mem_filter.mp hk).2]
  · intro x hx y hy eq
    exact inj x y ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) eq

private theorem inj_degree (x y : Cell) (e : degree x=degree y) (r : x.1=y.1) : x=y := by
  apply Prod.ext r
  unfold degree at e
  omega

private theorem axis_bound {X s c : ℝ} (xp : 0<X) (hl : 2500≤log X)
    (gap : s+1/2500≤0.693*c) {a : ℕ} (bound : (2:ℝ)^a≤X^s) :
    a∈range ⌊c*log X⌋₊ :=by
  have h:=log_le_log (by positivity) bound
  rw [log_pow,log_rpow xp] at h
  have lb : 0.693≤log 2:=by linarith only [Real.log_two_gt_d9]
  apply mem_range.mpr
  apply Nat.le_floor
  push_cast
  nlinarith only [mul_le_mul_of_nonneg_left lb (Nat.cast_nonneg a),
    mul_le_mul_of_nonneg_right gap (show 0≤log X by linarith),hl,h]

private theorem grid_size {K : Finset Cell} {X : ℝ} (xp : 0<X) (hl : 2500≤log X)
    (g : Footprint X K) : (K.card:ℝ)≤(log X)^2 ∧ ((K.image Prod.snd).card:ℝ)≤0.70*log X :=by
  let A:=range ⌊0.38*log X⌋₊
  let B:=range ⌊0.70*log X⌋₊
  have member k (hk : k∈K) : k∈A×ˢB:=mem_product.mpr
    ⟨axis_bound xp hl (by norm_num) (g.row_cap k hk),axis_bound xp hl (by norm_num) (g.col_cap k hk)⟩
  have hA : (A.card:ℝ)≤0.38*log X:=by simpa [A] using Nat.floor_le (show 0≤0.38*log X by linarith)
  have hB : (B.card:ℝ)≤0.70*log X:=by simpa [B] using Nat.floor_le (show 0≤0.70*log X by linarith)
  have big:=card_le_card member
  rw [card_product] at big
  have small : K.image Prod.snd ⊆ B:=by
    intro b hb
    obtain ⟨k,hk,rfl⟩:=mem_image.mp hb
    exact (mem_product.mp (member k hk)).2
  constructor
  · have h:=mul_le_mul hA hB (Nat.cast_nonneg _) (by linarith)
    calc (K.card:ℝ)≤A.card*B.card:=by exact_mod_cast big
         _≤_:=by nlinarith only [h,sq_nonneg (log X)]
  · exact (show ((K.image Prod.snd).card:ℝ)≤B.card by exact_mod_cast card_le_card small).trans hB

private theorem sum_high {X : ℝ} (xp : 0<X) (K : Finset Cell) (g : Footprint X K) :
    ∑k∈K,(X*(area k)^4*(row k))^(1/7:ℝ)≤42*X^(14/29:ℝ):=by
  unfold area row
  rw [sum_fibres K degree inj_degree (fun d a=>(X*((2:ℝ)^d)^4*2^a)^(1/7:ℝ))]
  apply high_sum _ _ xp
  · intro d hd
    obtain ⟨k,hk,rfl⟩:=mem_image.mp hd
    exact g.total k hk
  · intro d hd a ha
    obtain ⟨k,hk,rfl⟩:=mem_image.mp ha
    obtain ⟨hk,rfl⟩:=mem_filter.mp hk
    rw [mul_comm]
    exact g.row_area k (mem_filter.mp hk).1

private theorem column_crossed {X : ℝ} (xp : 0<X) (K : Finset Cell) (g : Footprint X K)
    (crossed : ∀k∈K,X^(2*(11/20-14/29):ℝ)/2≤row k) :
    ∑k∈K,area k/((sqrt 2)^k.1)≤10*X^(14/29:ℝ):=by
  unfold area
  rw [sum_fibres K degree inj_degree (fun d a=>(2:ℝ)^d/(sqrt 2)^a)]
  apply crossed_sum _ _ xp
  · intro d hd
    obtain ⟨k,hk,rfl⟩:=mem_image.mp hd
    exact g.total k hk
  · intro d hd a ha
    obtain ⟨k,hk,rfl⟩:=mem_image.mp ha
    exact crossed k (mem_filter.mp hk).1

private theorem sq_root_pow (a : ℕ) : ((sqrt 2)^a)^2=(2:ℝ)^a:=by
  rw [←pow_mul,Nat.mul_comm,pow_mul,sq_sqrt (by norm_num)]

private theorem col_eq (k : Cell) : sqrt (area k*col k)=col k*(sqrt 2)^k.1 :=by
  rw [sqrt_eq_iff_mul_self_eq_of_pos]
  · rw [area_eq]
    have h:=sq_root_pow k.1
    change ((2:ℝ)^k.2*(sqrt 2)^k.1)*((2:ℝ)^k.2*(sqrt 2)^k.1)=(2:ℝ)^k.1*2^k.2*2^k.2
    calc _=((sqrt 2)^k.1)^2*((2:ℝ)^k.2)^2:=by ring
         _=_:=by rw [h];ring
  · dsimp [col];positivity

private theorem column_short {X : ℝ} (xp : 0<X) (K : Finset Cell) (g : Footprint X K)
    (hnum : ((K.image Prod.snd).card:ℝ)≤0.70*log X):
    ∑k∈K,col k*(sqrt 2)^k.1 ≤2.4*log X*X^(14/29:ℝ):=by
  unfold col
  rw [sum_fibres K Prod.snd (fun _ _ s r=>Prod.ext r s) (fun b a=>(2:ℝ)^b*(sqrt 2)^a)]
  apply short_sum _ _ xp hnum
  intro d hd a ha
  obtain ⟨k,hk,rfl⟩:=mem_image.mp ha
  obtain ⟨hk,rfl⟩:=mem_filter.mp hk
  change col k*(sqrt 2)^k.1≤_
  rw [←col_eq]
  exact (sqrt_le_sqrt (g.col_area k (mem_filter.mp hk).1)).trans_eq (sqrt_sq (rpow_pos_of_pos xp _).le)


private theorem split_scale {X : ℝ} (xp : 0<X) (K : Finset Cell) (g : Footprint X K)
    {k : Cell} (hk : k∈K) :
    scale X k≤(X*area k^4*row k)^(1/7:ℝ)+sqrt (area k*col k)+2*X^(0.463:ℝ) :=by
  let D:=area k
  let M:=row k
  let N:=col k
  have dp : 0<D:=by dsimp [D,area];positivity
  have mp : 0<M:=by dsimp [M,row];positivity
  have np : 0<N:=by dsimp [N,col];positivity
  have p0 : 0≤min M N:=le_min mp.le np.le
  have root : min M N≤sqrt D:=by
    apply (le_sqrt p0 dp.le).mpr
    rw [sq,show D=M*N from area_eq k]
    exact mul_le_mul (min_le_left ..) (min_le_right ..) p0 mp.le
  have hx : 1≤X := by
    by_contra! hx
    have h:=rpow_lt_one xp.le hx (by norm_num : (0:ℝ)<11/20)
    have one : 1≤D:=one_le_pow₀ (by norm_num : (1:ℝ)≤2)
    exact (g.total k hk).not_gt (h.trans_le one)
  have rowroot : sqrt (D*M)≤X^(0.463:ℝ):=by
    have h:=sqrt_le_sqrt (mul_le_mul (g.total k hk) (g.row_cap k hk) mp.le (rpow_pos_of_pos xp _).le)
    apply h.trans
    rw [←rpow_add xp,sqrt_eq_rpow,←rpow_mul xp.le]
    apply rpow_le_rpow_of_exponent_le hx
    norm_num
  have low : sqrt (D^3*min M N/X)≤X^(0.463:ℝ):=by
    have h:=mul_le_mul (pow_le_pow_left₀ dp.le (g.total k hk) 3)
      (root.trans (sqrt_le_sqrt (g.total k hk))) p0 (by positivity)
    apply (sqrt_le_sqrt (div_le_div_of_nonneg_right h xp.le)).trans
    rw [sqrt_eq_rpow (X^_),←rpow_mul_natCast xp.le,←rpow_mul xp.le,←rpow_add xp]
    nth_rw 2 [←rpow_one X]
    rw [←rpow_sub xp,sqrt_eq_rpow,←rpow_mul xp.le]
    apply rpow_le_rpow_of_exponent_le hx
    norm_num
  have high : (X*D^4*min M N)^(1/7:ℝ)≤(X*D^4*M)^(1/7:ℝ) :=
    rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left (min_le_left ..) (by positivity)) (by norm_num)
  have term0 :=(rpow_pos_of_pos (mul_pos (mul_pos xp (pow_pos dp 4)) mp) (1/7:ℝ)).le
  have residual:=(rpow_pos_of_pos xp (0.463:ℝ)).le
  have long0:=sqrt_nonneg (D*N)
  change max (sqrt (D*max M N)) (max _ _)≤(X*D^4*M)^(1/7:ℝ)+sqrt (D*N)+_
  apply max_le
  · rcases le_total M N with h|h
    · rw [max_eq_right h];linarith only [term0,residual]
    · rw [max_eq_left h];linarith only [rowroot,long0,term0,residual]
  · exact max_le (by linarith only [high,long0,residual]) (by linarith only [low,long0,term0,residual])

private theorem joined {X B : ℝ} (xp : 0<X) (hl : 2500≤log X) (K : Finset Cell)
    (g : Footprint X K) (large : ∑k∈K,sqrt (area k*col k)≤B) :
    ∑k∈K,scale X k ≤44*X^(14/29:ℝ)+B :=by
  have small:=(grid_size xp hl g).1
  have total:=sum_high xp K g
  have residual:=residual_power xp hl (s:=0.463) le_rfl
  calc
    _ ≤ ∑k∈K,((X*area k^4*row k)^(1/7:ℝ)+sqrt (area k*col k)+2*X^(0.463:ℝ)):=sum_le_sum (fun _ hk=>split_scale xp K g hk)
    _ ≤ _:=by
      simp only [sum_add_distrib,sum_const,nsmul_eq_mul]
      nlinarith only [large,total,residual,mul_le_mul_of_nonneg_right small (rpow_pos_of_pos xp (0.463:ℝ)).le]

/-- Sum of all box scales in the class that reaches the crossing threshold. -/
theorem boxes_crossed {X : ℝ} (xp : 0<X) (hl : 2500≤log X) (K : Finset Cell)
    (g : Footprint X K) (crossed : ∀k∈K,X^(2*(11/20-14/29):ℝ)/2≤row k) :
    ∑k∈K,scale X k≤54*X^(14/29:ℝ):=by
  have sumc:=column_crossed xp K g crossed
  have eqn k : sqrt (area k*col k)=area k/(sqrt 2)^k.1:=by
    rw [col_eq,area_eq,eq_div_iff (by positivity)]
    calc _=col k*((sqrt 2)^k.1)^2:=by ring
         _=_:=by rw [sq_root_pow,mul_comm];rfl
  simp_rw [←eqn] at sumc
  linarith only [joined xp hl K g sumc]

/-- Sum of all box scales before the crossing threshold. -/
theorem boxes_short {X : ℝ} (xp : 0<X) (hl : 2500≤log X) (K : Finset Cell)
    (g : Footprint X K) :
    ∑k∈K,scale X k≤(44+2.4*log X)*X^(14/29:ℝ):=by
  have sumc:=column_short xp K g (grid_size xp hl g).2
  simp_rw [←col_eq] at sumc
  linarith only [joined xp hl K g sumc]

end
end LegendreP2.FullScore
