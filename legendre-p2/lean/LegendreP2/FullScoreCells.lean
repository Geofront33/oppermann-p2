module

public import LegendreP2.FullScoreDivisorError

@[expose] public section

namespace LegendreP2.FullScore.Masks
open NestedGeometry ScoredSieve ScoredSieve.Design NestedConclusion Real Finset Rosser
open scoped Classical
noncomputable section

structure Context (n cap : ℕ) : Prop where
  two : 2≤n
  height : 2500≤L n
  fits : (z n)^4≤(2:ℝ)^cap

theorem Context.pos {n cap} (ctx : Context n cap) : 0<L n:=by linarith only [ctx.height]
def Context.w {n cap} (ctx : Context n cap) (b : Bool) := axes n ctx.pos b

def Context.pick {n cap} (ctx : Context n cap) (b : Bool) (i : {i // i∈sources n cap b}) :
    Routed (A n) b := (source_route ctx.two ctx.pos ctx.fits i.2).choose

theorem Context.pick_spec {n cap} (ctx : Context n cap) (b : Bool) (i : {i // i∈sources n cap b}) :
    (ctx.w b).accepts (ctx.pick b i) ∧ (ctx.pick b i).p=i.1.1 ∧ (ctx.pick b i).xs.prod=i.1.2 ∧
    ∀k : Cell,FullScore.row k≤(ctx.pick b i).coords.1→FullScore.col k≤(ctx.pick b i).coords.2→Footprint (X n) {k}:=
  (source_route ctx.two ctx.pos ctx.fits i.2).choose_spec

def Context.cells {n cap} (ctx : Context n cap) (b : Bool) :=
  (sources n cap b).attach.image (fun i=>(ctx.pick b i).coords)

theorem Context.pick_read {n cap} (ctx : Context n cap) (b : Bool) (i : {i // i∈sources n cap b}) :
    readPair b (ctx.pick b i).coords=i.1:=by
  have h:=ctx.pick_spec b i
  rw [(ctx.pick b i).readPair_coords,h.2.1,h.2.2.1]

theorem Context.cells_iff {n cap} (ctx : Context n cap) (b : Bool) (m l : ℕ) :
    (m,l)∈ctx.cells b↔∃k,(ctx.w b).cell (A n) k m l:=by
  constructor
  · rintro hi
    obtain ⟨i,_,eq⟩:=mem_image.mp hi
    exact ⟨(ctx.pick b i).slot,((ctx.w b).cell_iff ..).mpr ⟨_,(ctx.pick_spec b i).1,eq,rfl⟩⟩
  · rintro ⟨k,hk⟩
    obtain ⟨r,ok,eq,tag⟩:=((ctx.w b).cell_iff ..).mp hk
    let i : {i // i∈sources n cap b}:=⟨(r.p,r.xs.prod),(accepts_iff ctx.pos ctx.fits r).mp ok⟩
    have s:=ctx.pick_spec b i
    have same : ctx.pick b i=r:=Routed.ext_modulus s.2.1 s.2.2.1
    exact mem_image.mpr ⟨i,mem_attach ..,by rw [same,eq]⟩

theorem Context.cells_footprint {n cap} (ctx : Context n cap) {b : Bool} {i : ℕ×ℕ} (hi : i∈ctx.cells b)
    {k : Cell} (hr : FullScore.row k ≤ i.1) (hc : FullScore.col k ≤ i.2) : Footprint (X n) {k} :=by
  obtain ⟨j,hj,rfl⟩:=mem_image.mp hi
  exact (ctx.pick_spec b j).2.2.2 k hr hc

theorem Context.cells_pos {n cap} (ctx : Context n cap) {b : Bool} {i : ℕ×ℕ} (hi : i∈ctx.cells b) :
    0 < i.1 ∧ 0 < i.2:=by
  obtain ⟨k,hk⟩:=(ctx.cells_iff b i.1 i.2).mp hi
  exact ⟨hk.2.1,hk.2.2.1⟩

theorem all_exact {X : ℝ} {b : Bool} (w : Axes X b) (A : ℝ) (m l : ℕ) :
    ((allTerms w A).map (fun t=>t.value m l)).sum=bit (∃k,w.cell A k m l):=by
  have alt : (∃k,w.cell A k m l) ↔ w.cell A .front m l ∨ w.cell A .one m l ∨ w.cell A .two m l:=by
    constructor
    · rintro ⟨k,h⟩;cases k <;> tauto
    · rintro (h|h|h) <;> exact ⟨_,h⟩
  simp only [allTerms,List.map_append,List.sum_append,slotTerms_exact,bit,alt]
  have dis (i j) (h : w.cell A i m l) (h' : w.cell A j m l):=w.disjoint_slots h h'
  split_ifs <;> norm_num <;> grind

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

theorem Context.short_value {n cap} (ctx : Context n cap) (b : Bool) (m l : ℕ) :
    (shortTerm (ctx.w b) (A n)).value m l=bit ((m,l)∈ctx.cells b ∧ (m:ℝ)<(A n)^3):=by
  rw [short_exact]
  congr 1
  apply propext
  rw [cells_iff]
  constructor
  · intro h;exact ⟨⟨_,h.1⟩,h.2⟩
  · rintro ⟨⟨k,hk⟩,sm⟩
    obtain ⟨r,_,eq,tag⟩:=((ctx.w b).cell_iff ..).mp hk
    have h:=small_slot r (show (r.coords.1:ℝ)<(A n)^3 by rw [eq];exact sm)
    exact ⟨(tag.symm.trans h) ▸ hk,sm⟩

theorem Context.long_value {n cap} (ctx : Context n cap) (b : Bool) (m l : ℕ) :
    ((longTerms (ctx.w b) (A n)).map (fun t=>t.value m l)).sum =
      bit ((m,l)∈ctx.cells b ∧ (A n)^3≤(m:ℝ)):=by
  have h:=all_exact (ctx.w b) (A n) m l
  rw [split_terms,List.map_cons,List.sum_cons,ctx.short_value] at h
  have hit:=ctx.cells_iff b m l
  by_cases live : (m,l)∈ctx.cells b <;> by_cases sm : (m:ℝ)<(A n)^3 <;>
    simp [bit,live,sm,←hit,le_of_not_gt,not_le.mpr] at h ⊢ <;> linear_combination h

def rectangleValue (n : ℕ) (b : Bool) (W : ℕ→ℝ) (m l : ℕ) : ℂ :=
  parity (factors m)*((W (markOf b l):ℂ)*parity (NestedGeometry.col b l))*
    (Bilinear.remainder (n^2:ℕ) (n^2+2*n:ℕ) ((m:ℝ)*l):ℂ)

theorem Context.physical_sum {n cap} (ctx : Context n cap) (b : Bool) (W : ℕ→ℝ) :
    (harmonics n cap b W:ℂ)=∑i∈ctx.cells b,rectangleValue n b W i.1 i.2:=by
  have inj : Function.Injective (fun i : {i // i∈sources n cap b}=>(ctx.pick b i).coords):=by
    intro i j eq
    apply Subtype.ext
    exact (ctx.pick_read b i).symm.trans ((congrArg (readPair b) eq).trans (ctx.pick_read b j))
  rw [cells,sum_image (fun i _ j _ h=>inj h)]
  unfold harmonics
  push_cast
  rw [←sum_attach (sources n cap b)]
  apply sum_congr rfl
  intro i hi
  let r:=ctx.pick b i
  have ⟨_,hp,hd,geo⟩:=ctx.pick_spec b i
  have mark:=r.readCol.1
  have sig:=r.sign
  have mod:=r.modulus
  have sign : (modulusSign i.1.2:ℂ)=parity r.xs:=by
    have proof:=source_iff ctx.pos b i.1.1 i.1.2 |>.mp i.2
    obtain ⟨xs,hxs,eq⟩:=proof.2
    have sub : (ordinary n cap).Sublist (DyadicRosserSchedule.schedule noClip cap):=List.filter_sublist
    have prime s (hs : s∈ordinary n cap):=DyadicRosserSchedule.pr (sub.subset hs)
    have nd:=(DyadicRosserSchedule.nd noClip cap).sublist (sub.map SieveStep.prime)
    have sg:=modulusSign_prod prime nd hxs
    have ord:=(DyadicRosserSchedule.decreasing noClip cap).sublist ((monomial_sublist hxs).trans (sub.map SieveStep.prime))
    have good q (hq : q∈xs):=(threshold_mem ctx.fits).mp ((monomial_sublist hxs).subset hq) |>.1
    have identical : xs=r.xs:=by rw [←factors_prod ord good,eq,←hd,factors_prod r.ord r.primes]
    rw [←eq,sg,identical,parity];push_cast;rfl
  change (W i.1.1:ℂ)*_*(Bilinear.remainder _ _ _:ℂ)=rectangleValue n b W r.coords.1 r.coords.2
  rw [factors_prod r.ord r.primes] at sig
  rw [sign,rectangleValue,mark,hp,sig]
  congr 1
  · ring
  · rw [←Nat.cast_mul,←Nat.cast_mul,mod,hp,hd,Nat.mul_comm]
    push_cast
    rfl

end
end LegendreP2.FullScore.Masks
