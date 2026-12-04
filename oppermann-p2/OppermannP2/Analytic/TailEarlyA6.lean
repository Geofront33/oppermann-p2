import OppermannP2.Analytic.TailEarlyA6Route
import OppermannP2.Analytic.TailEarlyA6Boxes
import OppermannP2.Analytic.TailEarlyA6Pricing
import LegendreP2.NestedResidual

/-! Full scored A6 error at either hard half-interval.
The structural proof adapts the checked LegendreP2.FullScoreCells,
FullScoreGrid, FullScoreGridPrice, and FullScoreRemainder proofs
(Apache-2.0) to variable endpoints and the early constants. -/

namespace OppermannP2.TailEarlyA6

open Finset Real LegendreP2 FullScore FullScore.Masks NestedGeometry Rosser ScoredSieve
open TailEarlyActual TailEarlyA6Route
open scoped Classical

noncomputable section

structure Context (X : ℝ) (cap : ℕ) : Prop where
  one : 1 < X
  height : 2490 ≤ log X
  fits : (zCut (log X))^4 ≤ (2:ℝ)^cap

def harmonics (cap : ℕ) (X U V : ℝ) (b : Bool) (W : ℕ→ℝ) : ℝ :=
  ∑ i∈TailEarlyA6Route.sources X cap b, W i.1 * modulusSign i.2 * Bilinear.remainder U V ((i.2*i.1:ℕ):ℝ)

theorem Context.pos {X : ℝ} {cap : ℕ} (ctx : Context X cap) : 0<log X:=by linarith only [ctx.height]
def Context.w {X : ℝ} {cap : ℕ} (ctx : Context X cap) (b : Bool) := axes X ctx.pos b

def Context.pick {X : ℝ} {cap : ℕ} (ctx : Context X cap) (b : Bool) (i : {i // i∈TailEarlyA6Route.sources X cap b}) :
    Routed (crossing X) b := (source_route ctx.one ctx.fits i.2).choose

theorem Context.pick_spec {X : ℝ} {cap : ℕ} (ctx : Context X cap) (b : Bool) (i : {i // i∈TailEarlyA6Route.sources X cap b}) :
    (ctx.w b).accepts (ctx.pick b i) ∧ (ctx.pick b i).p=i.1.1 ∧ (ctx.pick b i).xs.prod=i.1.2 ∧
    ∀k : Cell,FullScore.row k≤(ctx.pick b i).coords.1→FullScore.col k≤(ctx.pick b i).coords.2→Footprint X {k}:=
  (source_route ctx.one ctx.fits i.2).choose_spec

def Context.cells {X : ℝ} {cap : ℕ} (ctx : Context X cap) (b : Bool) :=
  (TailEarlyA6Route.sources X cap b).attach.image (fun i=>(ctx.pick b i).coords)

theorem Context.pick_read {X : ℝ} {cap : ℕ} (ctx : Context X cap) (b : Bool) (i : {i // i∈TailEarlyA6Route.sources X cap b}) :
    readPair b (ctx.pick b i).coords=i.1:=by
  have h:=ctx.pick_spec b i
  rw [(ctx.pick b i).readPair_coords,h.2.1,h.2.2.1]

theorem Context.cells_iff {X : ℝ} {cap : ℕ} (ctx : Context X cap) (b : Bool) (m l : ℕ) :
    (m,l)∈ctx.cells b↔∃k,(ctx.w b).cell (crossing X) k m l:=by
  constructor
  · rintro hi
    obtain ⟨i,_,eq⟩:=mem_image.mp hi
    exact ⟨(ctx.pick b i).slot,((ctx.w b).cell_iff ..).mpr ⟨_,(ctx.pick_spec b i).1,eq,rfl⟩⟩
  · rintro ⟨k,hk⟩
    obtain ⟨r,ok,eq,tag⟩:=((ctx.w b).cell_iff ..).mp hk
    let i : {i // i∈TailEarlyA6Route.sources X cap b}:=⟨(r.p,r.xs.prod),(accepts_iff ctx.pos ctx.fits r).mp ok⟩
    have s:=ctx.pick_spec b i
    have same : ctx.pick b i=r:=Routed.ext_modulus s.2.1 s.2.2.1
    exact mem_image.mpr ⟨i,mem_attach ..,by rw [same,eq]⟩

theorem Context.cells_footprint {X : ℝ} {cap : ℕ} (ctx : Context X cap) {b : Bool} {i : ℕ×ℕ} (hi : i∈ctx.cells b)
    {k : Cell} (hr : FullScore.row k ≤ i.1) (hc : FullScore.col k ≤ i.2) : Footprint X {k} :=by
  obtain ⟨j,hj,rfl⟩:=mem_image.mp hi
  exact (ctx.pick_spec b j).2.2.2 k hr hc

theorem Context.cells_pos {X : ℝ} {cap : ℕ} (ctx : Context X cap) {b : Bool} {i : ℕ×ℕ} (hi : i∈ctx.cells b) :
    0 < i.1 ∧ 0 < i.2:=by
  obtain ⟨k,hk⟩:=(ctx.cells_iff b i.1 i.2).mp hi
  exact ⟨hk.2.1,hk.2.2.1⟩

private theorem small_slot {A : ℝ} {b : Bool} (r : Routed A b) (hr : (r.coords.1:ℝ)<A^3) :
    r.slot=.front:=by
  have hz : r.pieces.suf=[]:=by
    cases h : r.route with
    | small _ _ _ suf=>exact suf
    | front _ _ _ suf _ _ _=>exact suf
    | ends q t xs zs split suf n p hit a last first=>
      have rw : (r.coords.1:ℝ)=(r.pieces.pre.prod:ℝ)*zs.prod*t:=by
        simp [Routed.coords,Pieces.row,suf];ring
      exact (hr.not_ge (rw ▸ first)).elim
  simp [Routed.slot,hz]

theorem Context.short_value {X : ℝ} {cap : ℕ} (ctx : Context X cap) (b : Bool) (m l : ℕ) :
    (shortTerm (ctx.w b) (crossing X)).value m l=FullScore.Masks.bit ((m,l)∈ctx.cells b ∧ (m:ℝ)<(crossing X)^3):=by
  rw [short_exact]
  congr 1
  apply propext
  rw [cells_iff]
  constructor
  · intro h;exact ⟨⟨_,h.1⟩,h.2⟩
  · rintro ⟨⟨k,hk⟩,sm⟩
    obtain ⟨r,_,eq,tag⟩:=((ctx.w b).cell_iff ..).mp hk
    have h:=small_slot r (show (r.coords.1:ℝ)<(crossing X)^3 by rw [eq];exact sm)
    exact ⟨(tag.symm.trans h) ▸ hk,sm⟩

theorem Context.long_value {X : ℝ} {cap : ℕ} (ctx : Context X cap) (b : Bool) (m l : ℕ) :
    ((longTerms (ctx.w b) (crossing X)).map (fun t=>t.value m l)).sum =
      FullScore.Masks.bit ((m,l)∈ctx.cells b ∧ (crossing X)^3≤(m:ℝ)):=by
  have h:=FullScore.Masks.all_exact (ctx.w b) (crossing X) m l
  rw [split_terms,List.map_cons,List.sum_cons,ctx.short_value] at h
  have hit:=ctx.cells_iff b m l
  by_cases live : (m,l)∈ctx.cells b <;> by_cases sm : (m:ℝ)<(crossing X)^3 <;>
    simp [FullScore.Masks.bit,live,sm,←hit,le_of_not_gt,not_le.mpr] at h ⊢ <;> linear_combination h

def rectangleValue (U V : ℝ) (b : Bool) (W : ℕ→ℝ) (m l : ℕ) : ℂ :=
  parity (factors m)*((W (markOf b l):ℂ)*parity (NestedGeometry.col b l))*
    (Bilinear.remainder U V ((m:ℝ)*l):ℂ)

theorem Context.physical_sum {X : ℝ} {cap : ℕ} (ctx : Context X cap) (b : Bool) (W : ℕ→ℝ) (U V : ℝ) :
    (harmonics cap X U V b W:ℂ)=∑i∈ctx.cells b,rectangleValue U V b W i.1 i.2:=by
  have inj : Function.Injective (fun i : {i // i∈TailEarlyA6Route.sources X cap b}=>(ctx.pick b i).coords):=by
    intro i j eq
    apply Subtype.ext
    exact (ctx.pick_read b i).symm.trans ((congrArg (readPair b) eq).trans (ctx.pick_read b j))
  rw [cells,sum_image (fun i _ j _ h=>inj h)]
  unfold harmonics
  push_cast
  rw [←sum_attach (TailEarlyA6Route.sources X cap b)]
  apply sum_congr rfl
  intro i hi
  let r:=ctx.pick b i
  have ⟨_,hp,hd,geo⟩:=ctx.pick_spec b i
  have mark:=r.readCol.1
  have sig:=r.sign
  have mod:=r.modulus
  have sign : (modulusSign i.1.2:ℂ)=parity r.xs:=by
    have proof:=source_iff (cap:=cap) ctx.pos b i.1.1 i.1.2 |>.mp i.2
    obtain ⟨xs,hxs,eq⟩:=proof.2
    have prime (s : SieveStep) (hs : s∈atThreshold cap (zCut (log X))) : s.prime.Prime :=
      ((threshold_primes ctx.fits s.prime).mp (List.mem_map.mpr ⟨s,hs,rfl⟩)).1
    have desc := prime_descending X cap
    have nd := desc.imp (fun h => ne_of_gt h)
    have sg := modulusSign_prod prime nd hxs
    have ord := desc.sublist (monomial_sublist hxs)
    have good (q : ℕ) (hq : q∈xs) :=
      ((threshold_primes ctx.fits q).mp ((monomial_sublist hxs).subset hq)).1
    have identical : xs=r.xs:=by rw [←factors_prod ord good,eq,←hd,factors_prod r.ord r.primes]
    rw [←eq,sg,identical,parity];push_cast;rfl
  change (W i.1.1:ℂ)*_*(Bilinear.remainder _ _ _:ℂ)=rectangleValue U V b W r.coords.1 r.coords.2
  rw [factors_prod r.ord r.primes] at sig
  rw [sign,rectangleValue,mark,hp,sig]
  congr 1
  · ring
  · rw [←Nat.cast_mul,←Nat.cast_mul,mod,hp,hd,Nat.mul_comm]

def Context.part {X : ℝ} {cap : ℕ} (ctx : Context X cap) (b crossed : Bool) :=
  (ctx.cells b).filter (fun i=>if crossed then (crossing X)^3≤(i.1:ℝ) else (i.1:ℝ)<(crossing X)^3)

def Context.boxes {X : ℝ} {cap : ℕ} (ctx : Context X cap) (b crossed : Bool) :=
  (ctx.part b crossed).image NestedGeometry.index

private theorem xy_band {m k : ℕ} (hm : 0 < m) :
    m∈NestedGeometry.band k ↔ m.log2=k := by
  rw [Nat.log2_eq_iff hm.ne']
  simp only [NestedGeometry.band,mem_Ico,pow_succ,Nat.mul_comm]

private theorem cell_fibres (I : Finset Cell) (pos : ∀i∈I,0 < i.1 ∧ 0 < i.2) (f : Cell→ℂ) :
    ∑i∈I,f i=∑k∈I.image NestedGeometry.index,
      ∑m∈NestedGeometry.band k.1,∑l∈NestedGeometry.band k.2,
        FullScore.Masks.bit ((m,l)∈I)*f (m,l):=by
  rw [←sum_fiberwise_of_maps_to (fun i=>mem_image_of_mem NestedGeometry.index (s:=I) (a:=i)) f]
  apply sum_congr rfl
  intro k hk
  let box:=NestedGeometry.band k.1×ˢNestedGeometry.band k.2
  have fibre : I.filter (fun i=>NestedGeometry.index i=k)=box.filter (·∈I):=by
    ext i
    simp only [mem_filter,box,mem_product]
    constructor
    · rintro ⟨hi,eq⟩
      have ⟨hp,hq⟩:=pos _ hi
      exact ⟨⟨(xy_band hp).mpr (congrArg Prod.fst eq),(xy_band hq).mpr (congrArg Prod.snd eq)⟩,hi⟩
    · rintro ⟨⟨hm,hl⟩,hi⟩
      have ⟨hp,hq⟩:=pos _ hi
      exact ⟨hi,Prod.ext ((xy_band hp).mp hm) ((xy_band hq).mp hl)⟩
  rw [fibre,sum_filter]
  dsimp only [box]
  rw [sum_product]
  apply sum_congr rfl
  intro m hm
  apply sum_congr rfl
  intro l hl
  by_cases h : (m,l)∈I <;> simp [FullScore.Masks.bit,h]

theorem Context.footprint {X : ℝ} {cap : ℕ} (ctx : Context X cap) (b crossed : Bool) :
    Footprint X (ctx.boxes b crossed) :=by
  have one k (hk : k∈ctx.boxes b crossed) : Footprint X {k}:=by
    obtain ⟨i,h,rfl⟩:=mem_image.mp hk
    have mem:=(mem_filter.mp h).1
    have p:=ctx.cells_pos mem
    apply ctx.cells_footprint mem
    · simpa [FullScore.row,NestedGeometry.index] using (show ((2^i.1.log2:ℕ):ℝ) ≤ i.1 by exact_mod_cast Nat.log2_self_le p.1.ne')
    · simpa [FullScore.col,NestedGeometry.index] using (show ((2^i.2.log2:ℕ):ℝ) ≤ i.2 by exact_mod_cast Nat.log2_self_le p.2.ne')
  exact ⟨fun k h=>(one k h).total k (mem_singleton_self _),
    fun k h=>(one k h).row_cap k (mem_singleton_self _),
    fun k h=>(one k h).col_cap k (mem_singleton_self _),
    fun k h=>(one k h).row_area k (mem_singleton_self _),
    fun k h=>(one k h).col_area k (mem_singleton_self _)⟩

theorem Context.Xpos {X : ℝ} {cap : ℕ} (ctx : Context X cap) : 0<X := zero_lt_one.trans ctx.one

theorem Context.crossed_scale {X : ℝ} {cap : ℕ} (ctx : Context X cap) (b : Bool) :
    ∑k∈ctx.boxes b true,scale X k ≤54*X^(14/29:ℝ):=by
  apply TailEarlyA6Boxes.boxes_crossed ctx.Xpos ctx.height _ (ctx.footprint b true)
  intro k hk
  obtain ⟨i,h,rfl⟩:=mem_image.mp hk
  have lower:=(mem_filter.mp h).2
  simp only [ite_true,crossing,←rpow_mul_natCast ctx.Xpos.le] at lower
  have a : (NestedGeometry.alpha/3:ℝ)*(3:ℕ)=2*(11/20-14/29) :=by
    norm_num [NestedGeometry.alpha,NestedGeometry.G,NestedGeometry.beta]
  rw [a] at lower
  have bound : i.1 < 2*2^i.1.log2:=by simpa [pow_succ,Nat.mul_comm] using Nat.lt_log2_self (n:=i.1)
  have real_bound : (i.1:ℝ)<2*(2:ℝ)^i.1.log2:=by exact_mod_cast bound
  change _≤(2:ℝ)^i.1.log2
  linarith only [lower,real_bound]

theorem Context.short_scale {X : ℝ} {cap : ℕ} (ctx : Context X cap) (b : Bool) :
    ∑k∈ctx.boxes b false,scale X k ≤(44+2.4*log X)*X^(14/29:ℝ):=
  TailEarlyA6Boxes.boxes_short ctx.Xpos ctx.height _ (ctx.footprint b false)

def fineSum {X : ℝ} {cap : ℕ} (ctx : Context X cap) (b crossed : Bool) (W : ℕ→ℝ) (U V : ℝ) :=
  ∑i∈ctx.part b crossed, rectangleValue U V b W i.1 i.2

theorem Context.short_boxes {X : ℝ} {cap : ℕ} (ctx : Context X cap) (b : Bool) (W : ℕ→ℝ) (U V : ℝ) :
    fineSum ctx b false W U V=∑k∈ctx.boxes b false,∑m∈NestedGeometry.band k.1,∑l∈NestedGeometry.band k.2,
    (shortTerm (ctx.w b) (crossing X)).value m l*rectangleValue U V b W m l:=by
  unfold fineSum boxes
  rw [cell_fibres (ctx.part b false) (fun _ h=>ctx.cells_pos (mem_filter.mp h).1) (fun i=>rectangleValue U V b W i.1 i.2)]
  simp_rw [ctx.short_value]
  simp [part]

theorem Context.long_boxes {X : ℝ} {cap : ℕ} (ctx : Context X cap) (b : Bool) (W : ℕ→ℝ) (U V : ℝ) :
    fineSum ctx b true W U V=∑k∈ctx.boxes b true,∑m∈NestedGeometry.band k.1,∑l∈NestedGeometry.band k.2,
    ((longTerms (ctx.w b) (crossing X)).map (fun t=>t.value m l)).sum*rectangleValue U V b W m l:=by
  unfold fineSum boxes
  rw [cell_fibres (ctx.part b true) (fun _ h=>ctx.cells_pos (mem_filter.mp h).1) (fun i=>rectangleValue U V b W i.1 i.2)]
  simp_rw [ctx.long_value]
  simp [part]

theorem Context.split_sum {X : ℝ} {cap : ℕ} (ctx : Context X cap) (b : Bool) (W : ℕ→ℝ) (U V : ℝ) :
    (harmonics cap X U V b W:ℂ)=fineSum ctx b false W U V+fineSum ctx b true W U V:=by
  rw [ctx.physical_sum b W U V]
  unfold fineSum part
  simp only [if_true,Bool.false_eq_true,if_false]
  rw [sum_filter,sum_filter,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases s : (i.1:ℝ)<(crossing X)^3 <;> simp [s,not_le.mpr,le_of_not_gt]


private theorem moveList {α β ι : Type*} (ts : List ι) (S : Finset α) (T : Finset β)
    (vals : ι→α→β→ℂ) (f : α→β→ℂ) :
    ∑m∈S,∑l∈T,(ts.map (fun t=>vals t m l)).sum*f m l =
    (ts.map (fun t=>∑m∈S,∑l∈T,vals t m l*f m l)).sum:=by
  induction ts with
  | nil=>simp
  | cons t ts ih=>simp only [List.map_cons,List.sum_cons,add_mul,sum_add_distrib,ih]

private def mAxis (m : ℕ) := parity (factors m)
private def lAxis (b : Bool) (W : ℕ→ℝ) (l : ℕ) :=
  (W (markOf b l):ℂ)*parity (NestedGeometry.col b l)

private theorem price {X U V : ℝ} {cap : ℕ} (ctx : Context X cap)
    (hu : X/2≤U ∧ U≤2*X) (hv : X/2≤V ∧ V≤2*X) (b crossed : Bool) (W : ℕ→ℝ)
    (hw : ∀p,|W p|≤1) (k : Cell) (hk : k∈ctx.boxes b crossed) :
    let S:=NestedGeometry.band k.1
    let T:=NestedGeometry.band k.2
    let E:=2.63*log X*FullScore.scale X k
    (‖∑m∈S,∑l∈T,(shortTerm (ctx.w b) (crossing X)).value m l*rectangleValue U V b W m l‖≤
      comparisons (log X)*E) ∧
    (‖∑m∈S,∑l∈T,((longTerms (ctx.w b) (crossing X)).map (fun t=>t.value m l)).sum*rectangleValue U V b W m l‖≤
      12*((TailEarlyA6Pricing.primeCost (log X))^2*(comparisons (log X))^3*E)):=by
  let M:ℕ:=2^k.1
  let N:ℕ:=2^k.2
  have xm : (1:ℝ)≤X := ctx.one.le
  have geo:=ctx.footprint b crossed
  have room : (M:ℝ)*N≤X^(11/20:ℝ):=by
    simpa only [M,N,Nat.cast_pow,Nat.cast_ofNat,area_eq,FullScore.row,FullScore.col] using geo.total k hk
  have zcap : (ctx.w b).Z≤⌈exp (0.124*log X)⌉₊ := by
    change ⌈zCut (log X)⌉₊≤_
    unfold zCut
    rw [show (31/250:ℝ)=0.124 by norm_num]
  have budget : (ctx.w b).J≤⌊(11/20:ℝ)*log X/(log 2/4)⌋₊ := le_rfl
  have result:=TailEarlyA6Pricing.short_long_box (ctx.w b) (crossing X) (M:=M) (N:=N) (by dsimp [M];positivity)
    (by dsimp [N];positivity) xm ctx.height room hu hv zcap budget mAxis (lAxis b W)
    (fun _ _ => (parity_norm _).le) (fun l _=>by
      simp only [lAxis,norm_mul,parity_norm,mul_one,Complex.norm_real,Real.norm_eq_abs]
      exact hw _)
  have eqn : priceScale X M N=2.63*log X*FullScore.scale X k:=by
    simp [priceScale,FullScore.scale,area_eq,FullScore.row,FullScore.col,M,N]
  rw [eqn] at result
  dsimp only
  rw [moveList]
  exact result

private theorem nonneg_comparisons {X : ℝ} {cap : ℕ} (ctx : Context X cap) : 0≤comparisons (log X):=by
  unfold comparisons
  have l:=ctx.height
  have t:=log_nonneg (show 1≤4*log X by linarith)
  linarith

theorem Context.short_budget {X U V : ℝ} {cap : ℕ} (ctx : Context X cap)
    (hu : X/2≤U ∧ U≤2*X) (hv : X/2≤V ∧ V≤2*X) (b : Bool) (W : ℕ→ℝ) (hw : ∀p,|W p|≤1) :
    ‖fineSum ctx b false W U V‖≤comparisons (log X)*(2.63*log X)*((44+2.4*log X)*X^(14/29:ℝ)):=by
  rw [ctx.short_boxes]
  calc
    _≤_:=norm_sum_le ..
    _≤∑k∈ctx.boxes b false,comparisons (log X)*(2.63*log X*FullScore.scale X k):=
      sum_le_sum (fun k hk=>(price ctx hu hv b false W hw k hk).1)
    _=comparisons (log X)*(2.63*log X)*∑k∈ctx.boxes b false,FullScore.scale X k:=by simp [mul_sum,mul_assoc]
    _≤_:=mul_le_mul_of_nonneg_left (ctx.short_scale b) (mul_nonneg (nonneg_comparisons ctx) (mul_nonneg (by norm_num) ctx.pos.le))

theorem Context.long_budget {X U V : ℝ} {cap : ℕ} (ctx : Context X cap)
    (hu : X/2≤U ∧ U≤2*X) (hv : X/2≤V ∧ V≤2*X) (b : Bool) (W : ℕ→ℝ) (hw : ∀p,|W p|≤1) :
    ‖fineSum ctx b true W U V‖≤12*((TailEarlyA6Pricing.primeCost (log X))^2*(comparisons (log X))^3)*(2.63*log X)*(54*X^(14/29:ℝ)):=by
  rw [ctx.long_boxes]
  calc
    _≤_:=norm_sum_le ..
    _≤∑k∈ctx.boxes b true,12*((TailEarlyA6Pricing.primeCost (log X))^2*(comparisons (log X))^3*(2.63*log X*FullScore.scale X k)):=
      sum_le_sum (fun k hk=>(price ctx hu hv b true W hw k hk).2)
    _=12*((TailEarlyA6Pricing.primeCost (log X))^2*(comparisons (log X))^3)*(2.63*log X)*∑k∈ctx.boxes b true,FullScore.scale X k:=by simp [mul_sum,mul_assoc]
    _≤_:=mul_le_mul_of_nonneg_left (ctx.crossed_scale b) (by have p:=nonneg_comparisons ctx;have h:=ctx.pos;positivity)


private def rawPrice (X : ℝ) : ℝ :=
  let L := log X
  let J := comparisons L
  let P := TailEarlyA6Pricing.primeCost L
  2.63*L*(24*55*P^2*J^3+2*(44+2.4*L)*J)

private theorem harmonics_bound {X U V : ℝ} {cap : ℕ} (ctx : Context X cap)
    (hu : X/2≤U ∧ U≤2*X) (hv : X/2≤V ∧ V≤2*X)
    (b : Bool) (W : ℕ→ℝ) (hw : ∀p, |W p|≤1) :
    |harmonics cap X U V b W| ≤ rawPrice X * X^(14/29:ℝ)/2 := by
  let L := log X
  let J := comparisons L
  let P := TailEarlyA6Pricing.primeCost L
  let B := X^(14/29:ℝ)
  have basic := (norm_add_le (fineSum ctx b false W U V) (fineSum ctx b true W U V)).trans
    (add_le_add (ctx.short_budget hu hv b W hw) (ctx.long_budget hu hv b W hw))
  rw [←ctx.split_sum b W U V,Complex.norm_real,Real.norm_eq_abs] at basic
  apply basic.trans
  have nonneg : 0≤P^2*J^3*L*B :=
    mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg (nonneg_comparisons ctx) 3))
      ctx.pos.le) (rpow_pos_of_pos ctx.Xpos _).le
  unfold rawPrice
  dsimp only
  change J*(2.63*L)*((44+2.4*L)*B)+12*(P^2*J^3)*(2.63*L)*(54*B) ≤
    2.63*L*(24*55*P^2*J^3+2*(44+2.4*L)*J)*B/2
  nlinarith only [nonneg]

private theorem harmonics_reindex (cap : ℕ) (X U V : ℝ) (b : Bool) (W : ℕ→ℝ) :
    harmonics cap X U V b W =
      ∑ p ∈ TailEarlyA6Route.marks X b, W p *
        (∑ d∈moduli (atThreshold cap (zCut (log X))) b (scoreLevel X b p),
          modulusSign d * Bilinear.remainder U V ((p*d:ℕ):ℝ)) := by
  unfold harmonics TailEarlyA6Route.sources
  rw [sum_biUnion]
  · apply sum_congr rfl
    intro p hp
    rw [mul_sum,sum_image]
    · apply sum_congr rfl
      intro d hd
      dsimp
      rw [Nat.mul_comm d p]
      ring
    · intro d _ e _ eq
      exact congrArg Prod.snd eq
  · intro p hp q hq neq
    apply disjoint_left.mpr
    rintro i hi hj
    obtain ⟨d,hd,eqd⟩ := mem_image.mp hi
    obtain ⟨e,he,eqe⟩ := mem_image.mp hj
    exact neq (congrArg Prod.fst (eqd.trans eqe.symm))

private def clippedMark (L : ℝ) (p : ℕ) := max 0 (markWeight L p)

private theorem clipped_le {L : ℝ} (hL : 0<L) (p : ℕ) : |clippedMark L p|≤1 := by
  unfold clippedMark markWeight
  rw [abs_of_nonneg (le_max_left ..)]
  apply max_le (by norm_num)
  have q := mul_nonneg (by norm_num : (0:ℝ)≤263/125)
    (div_nonneg (log_natCast_nonneg p) hL.le)
  linarith only [q]

private theorem clipped_eq {L : ℝ} (hL : 0<L) {p : ℕ}
    (hp : p∈TailA8Upstream.markedPrimes L) : clippedMark L p=markWeight L p := by
  obtain ⟨pr,_,high⟩ := TailA8Upstream.mem_markedPrimes.mp hp
  have pos : (0:ℝ)<p := Nat.cast_pos.mpr pr.pos
  have lt : log (p:ℝ)/L<125/263 := (div_lt_iff₀ hL).mpr ((log_lt_iff_lt_exp pos).mpr high)
  unfold clippedMark markWeight
  exact max_eq_right (by linarith only [lt])

private theorem floor_identity (A B X cap : ℕ) (hL : 0<log (X:ℝ)) :
    signedFloorAt A B X cap =
      (112/125:ℝ)*harmonics cap X A B false (fun _ => 1) -
      harmonics cap X A B true (clippedMark (log (X:ℝ))) := by
  rw [signedFloorAt_eq,harmonics_reindex,harmonics_reindex]
  simp only [TailEarlyA6Route.marks, scoreLevel, Bool.false_eq_true, ite_false, ite_true,
    sum_singleton,one_mul, Nat.cast_one]
  congr 1
  apply sum_congr rfl
  intro p hp
  rw [clipped_eq hL hp]

private theorem signed_raw {A B X cap : ℕ} (ctx : Context (X:ℝ) cap)
    (hu : (X:ℝ)/2≤A ∧ (A:ℝ)≤2*X) (hv : (X:ℝ)/2≤B ∧ (B:ℝ)≤2*X) :
    |signedFloorAt A B X cap| ≤ rawPrice X*(X:ℝ)^(14/29:ℝ) := by
  have base := harmonics_bound ctx hu hv false (fun _=>1) (by simp)
  have marks := harmonics_bound ctx hu hv true (clippedMark (log (X:ℝ))) (clipped_le ctx.pos)
  rw [floor_identity A B X cap ctx.pos]
  apply (abs_sub ..).trans
  rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤112/125)]
  have hbase := (mul_le_of_le_one_left (abs_nonneg _) (by norm_num : (112/125:ℝ)≤1)).trans base
  exact (add_le_add hbase marks).trans (le_of_eq (by ring))

/-- Full A6 with actual endpoints and any cap that includes the reference sieve. -/
theorem A6_at_cap {A B X cap : ℕ} (theta : DyadicPrimeMass.Theta4)
    (hu : (X:ℝ)/2≤A ∧ (A:ℝ)≤2*X) (hv : (X:ℝ)/2≤B ∧ (B:ℝ)≤2*X)
    (hL : 2490≤log (X:ℝ))
    (fits : (zCut (log (X:ℝ)))^4 ≤ (2:ℝ)^cap) : A6BoundAtCap A B X cap := by
  let L := log (X:ℝ)
  let z := zCut L
  let V := Volume.sieveVolume z
  have hp : 0<L := by linarith only [hL]
  have xone : (1:ℝ)<X := (log_pos_iff (Nat.cast_nonneg X)).mp hp
  have xpos : 0<(X:ℝ) := zero_lt_one.trans xone
  have ctx : Context (X:ℝ) cap := ⟨xone,hL,fits⟩
  have scale : (X:ℝ)^(14/29:ℝ) = sqrt (X:ℝ)*exp (-L/58) := by
    rw [sqrt_eq_rpow,rpow_def_of_pos xpos,rpow_def_of_pos xpos,←exp_add]
    congr 1
    change L*(14/29)=L*(1/2)+(-L/58)
    ring
  have hz : (2:ℝ)^22≤z := by
    change (2:ℝ)^22≤exp ((31/250:ℝ)*L)
    rw [←log_le_iff_le_exp (by norm_num : (0:ℝ)<2^22),log_pow]
    push_cast
    linarith only [log_two_lt_d9,hL]
  have den := ExplicitPrimeEstimates.density theta hz
  change (14/25:ℝ)<V*log z at den
  have lz : log z=(31/250:ℝ)*L := log_exp _
  rw [lz] at den
  have fit : (1:ℝ)≤(31/250*L/(14/25))*V := by
    have ff : (31/250*L/(14/25))*V=V*((31/250:ℝ)*L)/(14/25) := by ring
    rw [ff]
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<14/25)).mpr
    linarith only [den]
  have price : 0≤rawPrice X := by
    unfold rawPrice TailEarlyA6Pricing.primeCost
    dsimp only
    have nn := nonneg_comparisons ctx
    positivity
  unfold A6BoundAtCap
  dsimp only
  calc
    _ ≤ rawPrice X*(X:ℝ)^(14/29:ℝ) := signed_raw ctx hu hv
    _ = rawPrice X*(sqrt (X:ℝ)*exp (-L/58)) := by rw [scale]
    _ ≤ rawPrice X*(sqrt (X:ℝ)*exp (-L/58))*((31/250*L/(14/25))*V) := by
      exact le_mul_of_one_le_right (by positivity) fit
    _ = _ := by
      unfold rawPrice TailEarlyA6Pricing.primeCost TailEnvelope.envelope TailEnvelope.coefficient
      dsimp only [L,V,z,TailEarlyActual.zCut]
      ring

/-- Full A6 on the original six early rows. -/
theorem early_A6At {A B X : ℕ} (theta : DyadicPrimeMass.Theta4)
    (hu : (X:ℝ)/2≤A ∧ (A:ℝ)≤2*X) (hv : (X:ℝ)/2≤B ∧ (B:ℝ)≤2*X)
    (hL : 2490≤log (X:ℝ))
    (hi : TailEarlyRows.cutoffScore (log (X:ℝ))≤1787) : A6BoundAt A B X :=
  A6_at_cap theta hu hv hL (TailA8Upstream.early_cutoff_fits hi)

theorem early_A6 {A X : ℕ} (theta : DyadicPrimeMass.Theta4)
    (hAX : A≤X) (half : (X:ℝ)/2≤A) (hL : 2490≤log (X:ℝ))
    (hi : TailEarlyRows.cutoffScore (log (X:ℝ))≤1787) : A6Bound A X := by
  have nonneg : (0:ℝ)≤X := Nat.cast_nonneg X
  have h₁ : (X:ℝ)/2≤A ∧ (A:ℝ)≤2*X :=
    ⟨half,(Nat.cast_le.mpr hAX).trans (by linarith only [nonneg])⟩
  have h₂ : (X:ℝ)/2≤X ∧ (X:ℝ)≤2*X := by constructor <;> linarith only [nonneg]
  exact early_A6At theta h₁ h₂ hL hi

/-- The two actual half-intervals when both heights lie in the six
early certified rows, from the explicit prime estimates. -/
theorem early_holdsAt {n : ℕ} (hn : 199≤n)
    (theta : DyadicPrimeMass.Theta4) (root : ExplicitPrimeEstimates.ThetaRoot)
    (height : ∀ r, 2490≤log ((TailModel.ends n r).2:ℝ))
    (lo : ∀ r, 1782≤TailEarlyRows.cutoffScore (log ((TailModel.ends n r).2:ℝ)))
    (hi : ∀ r, TailEarlyRows.cutoffScore (log ((TailModel.ends n r).2:ℝ))≤1787) :
    HoldsAt n := by
  apply holdsAt_of_early_A6_theta hn theta root height lo hi
  intro r
  have geo := TailModel.half_geometry hn r
  exact early_A6 theta geo.1.le geo.2.1 (height r) (hi r)


private theorem log499 : log (499:ℝ) = log 5+2*log 10+log (499/500) := by
  rw [show (499:ℝ)=5*10^2*(499/500) by norm_num,
    log_mul (by norm_num) (by norm_num), log_mul (by norm_num) (by norm_num),log_pow]
  norm_num

private theorem log499_lower : -(1/499:ℝ) ≤ log (499/500) := by
  have h := log_le_sub_one_of_pos (show (0:ℝ)<500/499 by norm_num)
  rw [show (500/499:ℝ)=(499/500:ℝ)⁻¹ by norm_num,log_inv] at h
  linarith only [h]

theorem explicit_start :
    2490 ≤ log (((499:ℝ)*10^538)^2) := by
  rw [log_pow,log_mul (by norm_num) (by positivity),log_pow,log499,log_ten_eq]
  norm_num only [Nat.cast_ofNat]
  linarith only [log_five_gt_d9,log_two_gt_d9,log499_lower]

private theorem le_mul_decimal_power (a k : ℕ) : a ≤ a*10^k := by
  simpa only [mul_one] using Nat.mul_le_mul_left a (Nat.one_le_pow k 10 (by decide))

set_option maxRecDepth 4096 in
/-- A concrete integer band inside the six early rows. Its lower endpoint
is smaller than the previous tail threshold (5\cdot10^{540}). -/
theorem explicit_band {n : ℕ} (theta : DyadicPrimeMass.Theta4) (root : ExplicitPrimeEstimates.ThetaRoot)
    (lo : 499*10^538≤n) (hi : n<10^542) : HoldsAt n := by
  have hn : 199≤n := (by decide : 199≤499).trans ((le_mul_decimal_power 499 538).trans lo)
  have bounds (b : Bool) : n^2 ≤ (TailModel.ends n b).2 ∧ (TailModel.ends n b).2 ≤ (n+1)^2 := by
    have lp : n*(n+1)=n^2+n := by ring
    have rp : (n+1)^2=n^2+2*n+1 := by ring
    cases b <;> simp only [TailModel.ends,lp,rp,Bool.false_eq_true,ite_false,ite_true] <;> omega
  have start (b : Bool) : 2490≤log ((TailModel.ends n b).2:ℝ) := by
    have nlo : (499:ℝ)*10^538≤n := by exact_mod_cast lo
    have xlo : (n:ℝ)^2≤(TailModel.ends n b).2 := by exact_mod_cast (bounds b).1
    exact explicit_start.trans (log_le_log (by positivity)
      ((pow_le_pow_left₀ (by positivity) nlo 2).trans xlo))
  have stop (b : Bool) : log ((TailModel.ends n b).2:ℝ) ≤ 2497 := by
    have xp : (0:ℝ)<(TailModel.ends n b).2 := Nat.cast_pos.mpr
      ((Nat.pow_pos (by omega : 0<n)).trans_le (bounds b).1)
    have nup : ((n+1:ℕ):ℝ)≤(10:ℝ)^542 := by exact_mod_cast Nat.succ_le_of_lt hi
    have xup : ((TailModel.ends n b).2:ℝ)≤(((n+1:ℕ):ℝ)^2) := by exact_mod_cast (bounds b).2
    have logup := log_le_log xp (xup.trans (pow_le_pow_left₀ (by positivity) nup 2))
    rw [←pow_mul,log_pow,log_ten_eq] at logup
    norm_num only [Nat.cast_ofNat,Nat.reduceMul] at logup
    linarith only [logup,log_two_lt_d9,log_five_lt_d9]
  refine early_holdsAt hn theta root start
    (fun b => (TailEarlyRows.score_bounds (start b) ((stop b).trans (by norm_num))).1) ?_
  intro b
  unfold TailEarlyRows.cutoffScore
  apply Nat.ceil_le.mpr
  apply (div_le_iff₀ (log_pos (by norm_num : (1:ℝ)<2))).mpr
  norm_num only [Nat.cast_ofNat]
  linarith only [stop b,log_two_gt_d9]

end
end OppermannP2.TailEarlyA6
