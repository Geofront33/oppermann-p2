module

public import LegendreP2.FullScoreMaskDecode
public import LegendreP2.DyadicRosserModuli

@[expose] public section

namespace LegendreP2.FullScore.Masks
open NestedGeometry ScoredSieve ScoredSieve.Design NestedConclusion Real Finset Rosser
noncomputable section
open scoped Classical

def X (n : ℕ) : ℝ := (n^2+2*n:ℕ)
def A (n : ℕ) := (X n)^(NestedGeometry.alpha/3)

def axes (n : ℕ) (pos : 0<L n) (b : Bool) : Axes (X n) b where
  ordinary q:=q.Prime ∧ (q:ℝ)<z n
  mark p:=if b then p∈marked n else p=1
  strict q p ordinary mark hb:=by
    subst b
    have hp:=(marked_spec (by simpa using mark)).2.1
    exact_mod_cast ordinary.2.trans_le hp
  level p:=if b then markLevel n p else baseLevel n
  checked:=b
  J:=baseLevel n
  Z:=⌈z n⌉₊
  mark_budget p _ :=by
    cases b with
    | false=>rfl
    | true=>
      simp only [if_true,markLevel,baseLevel]
      apply Nat.floor_mono
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_trans (min_le_left ..)
        (sub_le_self _ (div_nonneg (Real.log_natCast_nonneg _) pos.le))) pos.le) delta_pos.le
  prime_budget p hp:=by exact_mod_cast hp.2.le.trans (Nat.le_ceil _)

def marks (n : ℕ) (b : Bool) : Finset ℕ:=if b then marked n else {1}

def sources (n cap : ℕ) (b : Bool) : Finset (ℕ×ℕ) :=
  (marks n b).biUnion (fun p=>(Rosser.moduli (ordinary n cap) b
    (if b then markLevel n p else baseLevel n)).image (fun d=>(p,d)))

theorem source_iff {n cap : ℕ} (hl : 0<L n) (b : Bool) (p d : ℕ) :
    (p,d)∈sources n cap b ↔ (axes n hl b).mark p ∧
      ∃xs∈monomials (ordinary n cap) b ((axes n hl b).level p),xs.prod=d :=by
  simp only [sources,mem_biUnion,mem_image,Rosser.mem_moduli,Prod.mk.injEq,exists_and_right,
    exists_eq_right_right']
  cases b <;> simp [axes,marks]

private theorem descending (n cap : ℕ) : (FullScore.primes n cap).Pairwise (·>·):=by
  have sub : (ordinary n cap).Sublist (DyadicRosserSchedule.schedule noClip cap):=List.filter_sublist
  exact (DyadicRosserSchedule.decreasing noClip cap).sublist (sub.map SieveStep.prime)

theorem accepts_iff {n cap : ℕ} (hl : 0<L n) (fits : (z n)^4≤(2:ℝ)^cap)
    {b : Bool} (r : Routed (A n) b) :
    (axes n hl b).accepts r ↔ (r.p,r.xs.prod)∈sources n cap b :=by
  rw [source_iff hl]
  constructor
  · rintro ⟨hm,hq,hr⟩
    refine ⟨hm,r.xs,(actual_monomials ..).mpr ⟨?_,hr⟩,rfl⟩
    have sub : r.xs⊆FullScore.primes n cap:=fun q h=>(threshold_mem fits).mpr (hq q h)
    exact List.sublist_of_subperm_of_pairwise (List.Nodup.subperm (r.ord.imp (fun h=>ne_of_gt h)) sub) r.ord (descending n cap)
  · rintro ⟨hm,xs,mon,eqn⟩
    have ⟨sub,ranked⟩:=(actual_monomials ..).mp mon
    have ord:= (descending n cap).sublist sub
    have ps (q) (hq : q∈xs) : q.Prime ∧ (q:ℝ)<z n:=(threshold_mem fits).mp (sub.subset hq)
    have eq : xs=r.xs:=by rw [←factors_prod ord (fun q h=>(ps q h).1),eqn,factors_prod r.ord r.primes]
    subst xs
    exact ⟨hm,ps,ranked⟩

/-- The real level and score level fit for the actual mark of either signed
sieve contribution, including the unmarked divisor one. -/
private theorem level {n p : ℕ} (hl : 0<L n) (b : Bool) (hm : (axes n hl b).mark p) :
    ∃D,NestedGeometry.Level (X n) p D b ∧ exp (delta*(axes n hl b).level p)≤D :=by
  cases b with
  | false=>exact ⟨X n^NestedGeometry.G,.base hm rfl,base_room hl⟩
  | true=>exact ⟨_,mark_level hl hm⟩

theorem source_route {n cap p d : ℕ} (hn : 2≤n) (hl : 0<L n) (fits : (z n)^4≤(2:ℝ)^cap) {b : Bool}
    (h : (p,d)∈sources n cap b) :
    ∃r : Routed (A n) b,(axes n hl b).accepts r ∧ r.p=p ∧ r.xs.prod=d ∧
      ∀k : Cell,FullScore.row k≤r.coords.1→FullScore.col k≤r.coords.2→Footprint (X n) {k} :=by
  obtain ⟨hm,xs,mon,rfl⟩:=(source_iff hl b p d).mp h
  have ⟨sub,hr⟩:=(actual_monomials ..).mp mon
  have ord:=(descending n cap).sublist sub
  have ps q (hq : q∈xs) := (threshold_mem fits).mp (sub.subset hq)
  obtain ⟨D,lev,room⟩:=level hl b hm
  obtain ⟨v,route,foot⟩:=scored_geometry hn lev room mon
  have flag : if b then p.Prime ∧ ∀q∈xs,q<p else p=1:=by
    cases b with
    | false=>exact hm
    | true=>exact ⟨(marked_spec hm).1,fun q hq=>(axes n hl true).strict q p (ps q hq) hm rfl⟩
  let r : Routed (A n) b:=⟨xs,p,ord,(fun q hq=>(ps q hq).1),flag,v,route⟩
  exact ⟨r,⟨hm,ps,hr⟩,rfl,rfl,fun k hm hn=>foot k hm (by simpa [r,Routed.coords] using hn)⟩

end
end LegendreP2.FullScore.Masks
