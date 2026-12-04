import OppermannP2.Analytic.TailEarlyActual
import LegendreP2.FullScoreCells

/-! The scored Rosser factor route at a general reference endpoint.
The fixed-square routing proof in LegendreP2.FullScoreSources
(Apache-2.0) supplies the factor geometry and mask decoder. -/

namespace OppermannP2.TailEarlyA6Route

open Finset Real LegendreP2 FullScore FullScore.Masks NestedGeometry Rosser ScoredSieve TailEarlyActual
open scoped Classical

noncomputable section

def crossing (X : ℝ) : ℝ := X^(NestedGeometry.alpha/3)

def axes (X : ℝ) (pos : 0<log X) (b : Bool) : FullScore.Masks.Axes X b where
  ordinary q := q.Prime ∧ (q:ℝ)<zCut (log X)
  mark p := if b then p∈TailA8Upstream.markedPrimes (log X) else p=1
  strict q p ordinary mark hb := by
    subst b
    have hp := (TailA8Upstream.mem_markedPrimes.mp (by simpa using mark)).2.1
    exact_mod_cast ordinary.2.trans_le hp
  level p := if b then upperRank (log X) p else lowerRank (log X)
  checked := b
  J := lowerRank (log X)
  Z := ⌈zCut (log X)⌉₊
  mark_budget p _ := by
    cases b
    · rfl
    · simp only [ite_true,upperRank,lowerRank]
      apply Nat.floor_mono
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_trans (min_le_left ..)
        (sub_le_self _ (div_nonneg (Real.log_natCast_nonneg _) pos.le))) pos.le) ScoredSieve.Design.delta_pos.le
  prime_budget p hp := by exact_mod_cast hp.2.le.trans (Nat.le_ceil _)

def marks (X : ℝ) (b : Bool) : Finset ℕ :=
  if b then TailA8Upstream.markedPrimes (log X) else {1}

def scoreLevel (X : ℝ) (b : Bool) (p : ℕ) : ℕ :=
  if b then upperRank (log X) p else lowerRank (log X)

def sources (X : ℝ) (cap : ℕ) (b : Bool) : Finset (ℕ × ℕ) :=
  (marks X b).biUnion (fun p => (moduli (atThreshold cap (zCut (log X))) b (scoreLevel X b p)).image (fun d => (p,d)))

theorem source_iff {X : ℝ} {cap : ℕ} (hl : 0<log X) (b : Bool) (p d : ℕ) :
    (p,d)∈sources X cap b ↔ (axes X hl b).mark p ∧
      ∃ xs∈monomials (atThreshold cap (zCut (log X))) b ((axes X hl b).level p), xs.prod=d := by
  simp only [sources,mem_biUnion,mem_image,Rosser.mem_moduli,Prod.mk.injEq,exists_and_right,
    exists_eq_right_right']
  cases b <;> simp [axes,marks,scoreLevel]

private theorem inSchedule {X : ℝ} {cap : ℕ} {s : SieveStep} (hs : s∈atThreshold cap (zCut (log X))) :
    s∈DyadicRosserSchedule.schedule noClip cap := by
  exact (List.mem_filter.mp hs).1

theorem prime_descending (X : ℝ) (cap : ℕ) :
    ((atThreshold cap (zCut (log X))).map SieveStep.prime).Pairwise (·>·) := by
  exact (DyadicRosserSchedule.decreasing noClip cap).sublist (List.filter_sublist.map _)

private theorem actual_monomials (X : ℝ) (cap : ℕ) (b : Bool) (j : ℕ) (xs : List ℕ) :
    xs∈monomials (atThreshold cap (zCut (log X))) b j ↔
      xs.Sublist ((atThreshold cap (zCut (log X))).map SieveStep.prime) ∧ passes j b xs := by
  apply FullScore.monomials_exact
  · intro s hs
    exact (DyadicRosserSchedule.label (inSchedule hs)).2.1.symm
  · intro s hs k
    exact FullScore.no_clear (inSchedule hs) k

theorem threshold_primes {X : ℝ} {cap : ℕ} (fits : (zCut (log X))^4≤(2:ℝ)^cap) (p : ℕ) :
    p∈(atThreshold cap (zCut (log X))).map SieveStep.prime ↔ p.Prime ∧ (p:ℝ)<zCut (log X) := by
  exact ScoredSieve.threshold_mem fits

theorem accepts_iff {X : ℝ} {cap : ℕ} (hl : 0<log X) (fits : (zCut (log X))^4≤(2:ℝ)^cap)
    {b : Bool} (r : Routed (crossing X) b) :
    (axes X hl b).accepts r ↔ (r.p,r.xs.prod)∈sources X cap b := by
  rw [source_iff hl]
  constructor
  · rintro ⟨hm,hq,hr⟩
    refine ⟨hm,r.xs,(actual_monomials ..).mpr ⟨?_,hr⟩,rfl⟩
    have sub : r.xs⊆(atThreshold cap (zCut (log X))).map SieveStep.prime := fun q h => (threshold_primes fits q).mpr (hq q h)
    exact List.sublist_of_subperm_of_pairwise
      (List.Nodup.subperm (r.ord.imp (fun h => ne_of_gt h)) sub) r.ord (prime_descending X cap)
  · rintro ⟨hm,xs,mon,eqn⟩
    have ⟨sub,ranked⟩ := (actual_monomials ..).mp mon
    have ord := (prime_descending X cap).sublist sub
    have ps (q : ℕ) (hq : q∈xs) := (threshold_primes fits q).mp (sub.subset hq)
    have eq : xs=r.xs := by rw [←factors_prod ord (fun q h => (ps q h).1),eqn,factors_prod r.ord r.primes]
    subst xs
    exact ⟨hm,ps,ranked⟩

private theorem floor_room {c L : ℝ} (hc : 0≤c*L) :
    exp (ScoredSieve.Design.delta*⌊c*L/ScoredSieve.Design.delta⌋₊)≤exp (L*c) := by
  apply exp_le_exp.mpr
  have le := Nat.floor_le (div_nonneg hc ScoredSieve.Design.delta_pos.le)
  linarith only [(le_div_iff₀ ScoredSieve.Design.delta_pos).mp le]

private theorem level {X : ℝ} {p : ℕ} (hx : 0<X) (hl : 0<log X) (b : Bool)
    (hm : (axes X hl b).mark p) :
    ∃ D, Level X p D b ∧ exp (ScoredSieve.Design.delta*(axes X hl b).level p)≤D := by
  let L := log X
  cases b with
  | false =>
    refine ⟨X^NestedGeometry.G,.base hm rfl,?_⟩
    rw [rpow_def_of_pos hx]
    change exp (ScoredSieve.Design.delta*lowerRank L) ≤ exp (L*NestedGeometry.G)
    rw [show NestedGeometry.G=(11/20:ℝ) by norm_num [NestedGeometry.G]]
    exact floor_room (c:=11/20) (L:=L) (mul_nonneg (by norm_num) hl.le)
  | true =>
    obtain ⟨pr,low,high⟩ := TailA8Upstream.mem_markedPrimes.mp hm
    let t := log (p:ℝ)/L
    let c := min (11/20-t) (2*(14/29-t))
    have pp : 0<(p:ℝ) := Nat.cast_pos.mpr pr.pos
    have tlo : (31/250:ℝ)≤t := (le_div_iff₀ hl).mpr ((le_log_iff_exp_le pp).mpr low)
    have thi : t<125/263 := (div_lt_iff₀ hl).mpr ((log_lt_iff_lt_exp pp).mpr high)
    have c0 : 0≤c := le_min (by linarith only [thi]) (by linarith only [thi])
    have log_id : L*t=log p := by dsimp [t];rw [mul_comm,div_mul_cancel₀ _ hl.ne']
    refine ⟨exp (L*c),?_,?_⟩
    · apply Level.marked t rfl
      · rw [rpow_def_of_pos hx]
        change _=exp (L*t)
        rw [log_id,exp_log pp]
      · constructor
        · simpa only [show NestedGeometry.u=(31/250:ℝ) by norm_num [NestedGeometry.u]] using tlo
        · simpa only [show NestedGeometry.vmax=(125/263:ℝ) by norm_num [NestedGeometry.vmax]] using thi.le
      · rw [rpow_def_of_pos hx,←exp_log pp,←exp_sub]
        congr 1
        change L*c=L*min NestedGeometry.G (2*NestedGeometry.beta-t)-log p
        rw [←log_id,←mul_sub]
        congr 1
        unfold c
        rw [show NestedGeometry.G=(11/20:ℝ) by norm_num [NestedGeometry.G],←min_sub_sub_right]
        congr 1
        unfold NestedGeometry.beta
        ring
    · exact floor_room (mul_nonneg c0 hl.le)

theorem source_route {X : ℝ} {cap : ℕ} (hx : 1<X) (fits : (zCut (log X))^4≤(2:ℝ)^cap)
    {b : Bool} {p d : ℕ} (h : (p,d)∈sources X cap b) :
    ∃ r : Routed (crossing X) b,(axes X (log_pos hx) b).accepts r ∧ r.p=p ∧ r.xs.prod=d ∧
      ∀ k : Cell,FullScore.row k≤r.coords.1→FullScore.col k≤r.coords.2→Footprint X {k} := by
  let hl := log_pos hx
  obtain ⟨hm,xs,mon,rfl⟩ := (source_iff hl b p d).mp h
  have ⟨sub,rank⟩ := (actual_monomials ..).mp mon
  have ord := (prime_descending X cap).sublist sub
  have ps (q : ℕ) (hq : q∈xs) := (threshold_primes fits q).mp (sub.subset hq)
  obtain ⟨D,lev,room⟩ := level (zero_lt_one.trans hx) hl b hm
  have support := rank_real (P:=1) (by decide)
    (by simpa only [Nat.cast_one,one_mul] using room) (fun q hq => (ps q hq).1) rank
  have cut (q : ℕ) (hq : q∈xs) : (q:ℝ)≤X^NestedGeometry.u := by
    rw [rpow_def_of_pos (zero_lt_one.trans hx)]
    exact (ps q hq).2.le.trans_eq (by unfold zCut; congr 1; ring)
  obtain ⟨v,route,bounds⟩ := NestedGeometry.paper_geometry hx lev support ord (fun q hq => (ps q hq).1.one_lt.le) cut
  have flag : if b then p.Prime ∧ ∀q∈xs,q<p else p=1 := by
    cases b
    · exact hm
    · exact ⟨(TailA8Upstream.mem_markedPrimes.mp hm).1,
        fun q hq => (axes X hl true).strict q p (ps q hq) hm rfl⟩
  let r : Routed (crossing X) b := ⟨xs,p,ord,(fun q hq => (ps q hq).1),flag,v,route⟩
  refine ⟨r,⟨hm,ps,rank⟩,rfl,rfl,?_⟩
  intro k hr hc
  let M := (2^k.1:ℕ)
  let N := (2^k.2:ℕ)
  have mr : (M:ℝ)=FullScore.row k := by simp [M,FullScore.row]
  have nc : (N:ℝ)=FullScore.col k := by simp [N,FullScore.col]
  have mr' : M≤v.row := by exact_mod_cast (mr ▸ hr : (M:ℝ)≤v.row)
  have nc' : N≤p*v.mid.prod := by
    have real : (N:ℝ)≤((p*v.mid.prod:ℕ):ℝ) := by
      simpa only [nc,r,Routed.coords] using hc
    exact_mod_cast real
  obtain ⟨a,rc,ra,ca,cc⟩ := bounds M N mr' nc'
  have prod : (M:ℝ)*N=area k := by rw [mr,nc,area_eq]
  rw [prod] at a ra ca
  rw [mr] at rc ra
  rw [nc] at cc
  have ci : area k*FullScore.col k≤(X^NestedGeometry.beta)^2 := by
    apply le_trans _ ca
    apply mul_le_mul_of_nonneg_left _ (by dsimp [area];positivity)
    rw [←nc]
    exact_mod_cast le_max_right M N
  constructor <;> intro w hw <;> obtain rfl := mem_singleton.mp hw
  · simpa only [show NestedGeometry.G=11/20 by norm_num [NestedGeometry.G]] using a
  · simpa only [show NestedGeometry.alpha+NestedGeometry.u=2*(11/20-14/29)+31/250 by
      norm_num [NestedGeometry.alpha,NestedGeometry.G,NestedGeometry.beta,NestedGeometry.u]] using rc
  · convert cc using 2 <;> norm_num [NestedGeometry.vmax]
  · simpa only [show 4*NestedGeometry.alpha/3+NestedGeometry.G=4*(2*(11/20-14/29))/3+11/20 by
      norm_num [NestedGeometry.alpha,NestedGeometry.G,NestedGeometry.beta]] using ra
  · exact ci

end

end OppermannP2.TailEarlyA6Route
