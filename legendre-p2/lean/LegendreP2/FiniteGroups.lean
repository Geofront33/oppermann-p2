module

public import LegendreP2.FiniteSieve
public import LegendreP2.Grid

@[expose] public section

namespace LegendreP2.FiniteSieve
open Finset BlockSieve FiniteTriangle

abbrev CoeffRow := Array (ℕ×ℕ)
def readCoeff (a : CoeffRow) (i : ℕ) : ℕ×ℕ := a[i]?.getD (0,0)

def updateCoeff (D p : ℕ) (a : CoeffRow) : CoeffRow :=
  Array.ofFn (n:=D+1) (fun i =>
    match i.val with
    | 0 => readCoeff a 0
    | j+1 => let prev := readCoeff a j
             let old := readCoeff a (j+1)
             (old.1 + prev.1/p, old.2 + Elementary.up prev.2 p))

/-- Input primes are in reverse insertion order, so every entry reads only
the preceding stage; this gives the usual descending in-place update. -/
def coeffs (Q D : ℕ) : List ℕ → CoeffRow
  | [] => Array.ofFn (n:=D+1) (fun i => if i.val=0 then (Q,Q) else (0,0))
  | p::ps => updateCoeff D p (coeffs Q D ps)

def CoeffSound (Q D : ℕ) (B : Finset ℕ) (a : CoeffRow) : Prop :=
  ∀ i ≤ D, ((readCoeff a i).1:ℝ) ≤ Q*coeff B i ∧ Q*coeff B i ≤ (readCoeff a i).2

theorem coeffs_sound (Q D : ℕ) (ps : List ℕ) (hn : ps.Nodup) (hp : ∀ p ∈ ps, 0 < p) :
    CoeffSound Q D ps.toFinset (coeffs Q D ps) := by
  induction ps with
  | nil =>
    intro i hi
    have hi' : i<D+1 := by omega
    cases i with
    | zero => simp [coeffs,readCoeff,hi',coeff,divisor]
    | succ j =>
      have e : (∅ : Finset ℕ).powersetCard (j+1) = ∅ := powersetCard_eq_empty.mpr (by simp)
      simp [coeffs,readCoeff,hi',coeff,e]
  | cons p ps ih =>
    obtain ⟨fresh,nodup⟩ := List.nodup_cons.mp hn
    have old := ih nodup (fun q hq => hp _ (List.mem_cons_of_mem _ hq))
    have pos := hp p (List.mem_cons_self ..)
    have pr : 0 < (p:ℝ) := by exact_mod_cast pos
    intro i hi
    have hi' : i<D+1 := by omega
    cases i with
    | zero =>
      simpa [coeffs,updateCoeff, readCoeff,hi',coeff,divisor] using old 0 (by omega)
    | succ i =>
      have hj : i≤D := by omega
      simp only [List.toFinset_cons,coeffs,updateCoeff,readCoeff,
        Array.getElem?_eq_getElem,Array.size_ofFn,hi',Array.getElem_ofFn,Option.getD_some,
        coeff_insert ps.toFinset p i (by simpa using fresh)]
      let a := coeffs Q D ps
      change ((readCoeff a (i+1)).1 + ((readCoeff a i).1/p) : ℕ) ≤
        (Q:ℝ)*(coeff ps.toFinset (i+1)+(p:ℝ)⁻¹*coeff ps.toFinset i) ∧
        (Q:ℝ)*(coeff ps.toFinset (i+1)+(p:ℝ)⁻¹*coeff ps.toFinset i) ≤
        ((readCoeff a (i+1)).2 + Elementary.up (readCoeff a i).2 p : ℕ)
      have floor' : (((readCoeff a i).1/p : ℕ):ℝ) ≤ ((readCoeff a i).1:ℝ)/p := by
        apply (le_div_iff₀ pr).mpr
        exact_mod_cast Nat.div_mul_le_self (readCoeff a i).1 p
      have low := floor'.trans (div_le_div_of_nonneg_right (old i hj).1 pr.le)
      have high := (div_le_div_of_nonneg_right (old i hj).2 pr.le).trans
        (up_real (readCoeff a i).2 p pos)
      have hx : (Q:ℝ)*(coeff ps.toFinset (i+1)+(p:ℝ)⁻¹*coeff ps.toFinset i) =
        (Q:ℝ)*coeff ps.toFinset (i+1) + ((Q:ℝ)*coeff ps.toFinset i)/p := by ring
      rw [hx]; push_cast
      exact ⟨add_le_add (old (i+1) hi).1 low,add_le_add (old (i+1) hi).2 high⟩

def fromPrimes (Q top v : ℕ) (ps : List ℕ) : Group :=
  let c := coeffs Q (top/v) ps
  ⟨v,ps.length,fun i => (readCoeff c i).1,fun i => (readCoeff c i).2⟩

theorem fromPrimes_certifies (Q top v : ℕ) (ps : List ℕ) (hv : 0<v) (hn : ps.Nodup)
    (hp : ∀ p ∈ ps, p.Prime) (scores : ∀ p ∈ ps, p^128 ≤ 2^v) :
    Certifies Q top ps.toFinset (fromPrimes Q top v ps) where
  score_pos := hv
  card := List.toFinset_card_of_nodup hn
  primes p h := hp p (List.mem_toFinset.mp h)
  scored p h := scores p (List.mem_toFinset.mp h)
  enclosure i hi := coeffs_sound Q (top/v) ps hn (fun p h => (hp p h).pos) i
    ((Nat.le_div_iff_mul_le hv).mpr hi)

/-- Each pair gives the score and primes in reverse insertion order; the list
of blocks is also reversed, so its head is the final processed block. -/
abbrev Bins := List (ℕ×List ℕ)
def contents (bs : Bins) : Finset ℕ := (bs.flatMap Prod.snd).toFinset

def run (Q top : ℕ) (x : ℕ→ℕ) : Bins → Table
  | [] => seed Q x
  | (v,ps)::bs => step Q top (fromPrimes Q top v ps) (run Q top x bs)

theorem run_sound {Q top n : ℕ} {x : ℕ→ℕ} (bs : Bins) (hQ : 0<Q)
    (init : Sound Q n top ∅ (seed Q x)) (hn : (bs.flatMap Prod.snd).Nodup)
    (good : ∀ c∈bs, 0<c.1 ∧ ∀ p∈c.2, p.Prime ∧ p^128 ≤ 2^c.1) :
    Sound Q n top (contents bs) (run Q top x bs) := by
  induction bs with
  | nil => simpa [contents,run] using init
  | cons c bs ih =>
    rcases c with ⟨v,ps⟩
    obtain ⟨hv,hp⟩ := good _ (List.mem_cons_self ..)
    rw [List.flatMap_cons,List.nodup_append] at hn
    obtain ⟨fresh,rest,dis⟩ := hn
    have good' : ∀ c∈bs, 0<c.1 ∧ ∀ p∈c.2, p.Prime ∧ p^128 ≤ 2^c.1 :=
      fun c h => good c (List.mem_cons_of_mem _ h)
    have hc := fromPrimes_certifies Q top v ps hv fresh (fun p h => (hp p h).1)
      (fun p h => (hp p h).2)
    have hP : ∀ p∈contents bs, p.Prime := by
      intro p hm
      obtain ⟨c,hc,hm⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hm)
      exact ((good' c hc).2 p hm).1
    have hd : Disjoint ps.toFinset (contents bs) := by
      rw [Finset.disjoint_left]
      intro p hp hq
      exact dis p (List.mem_toFinset.mp hp) p (List.mem_toFinset.mp hq) rfl
    simpa [contents,run,Finset.union_comm] using step_sound hc (ih rest good') hQ hP hd

private theorem edge_pow (s : ℕ) : (Cutpoints.edge s)^128 = (2:ℝ)^s := by
  rw [Cutpoints.edge, ←Real.rpow_mul_natCast (by norm_num)]
  norm_num

theorem scored_iff (p v : ℕ) : p^128 ≤ 2^v ↔ (p:ℝ) ≤ Cutpoints.edge v := by
  have h : 0 ≤ Cutpoints.edge v := by unfold Cutpoints.edge; positivity
  constructor
  · intro hv
    apply le_of_pow_le_pow_left₀ (n:=128) (by decide) h
    rw [edge_pow]; exact_mod_cast hv
  · intro hv
    have pwr := pow_le_pow_left₀ (Nat.cast_nonneg p) hv 128
    rw [edge_pow] at pwr
    exact_mod_cast pwr

private theorem grid_ratio {d s h n : ℕ} (score : d^128 ≤ 2^s) (hh : Cutpoints.edge h ≤ H n) :
    (d:ℝ)/H n ≤ (Grid.upper ((s:ℤ)-h):ℝ)/Grid.Q := by
  have hp : 0<Cutpoints.edge h := by unfold Cutpoints.edge; positivity
  have hq : 0 < (Grid.Q:ℝ) := by norm_num [Grid.Q]
  have hg := Grid.upper_bound ((s:ℤ)-h)
  rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast,Cutpoints.edge,sub_div,
    Real.rpow_sub (by norm_num)] at hg
  apply (div_le_div_of_nonneg_left (Nat.cast_nonneg d) hp hh).trans
  apply (div_le_div_of_nonneg_right ((scored_iff d s).mp score) hp.le).trans
  apply (le_div_iff₀ hq).mpr
  simpa [Cutpoints.edge,mul_comm] using hg

theorem row_height {e n : ℕ} (he : 4096 ≤ e) (low : 2^e ≤ (n+1)^128) :
    Cutpoints.edge (e+127:ℕ) ≤ H n := by
  have npos : (0:ℝ) ≤ n+1 := add_nonneg (Nat.cast_nonneg n) zero_le_one
  have edge₁ : Cutpoints.edge e ≤ (n:ℝ)+1 := by
    apply le_of_pow_le_pow_left₀ (n:=128) (by decide) npos
    rw [edge_pow]; exact_mod_cast low
  have edge₂ : Cutpoints.edge (127:ℕ) ≤ 199/100 := by
    apply le_of_pow_le_pow_left₀ (n:=128) (by decide) (by norm_num : (0:ℝ) ≤ 199/100)
    rw [edge_pow]; norm_num
  have e₀ : Cutpoints.edge (4096:ℕ) ≤ Cutpoints.edge e := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    exact div_le_div_of_nonneg_right (by exact_mod_cast he) (by norm_num)
  have hlarge : (100:ℝ) ≤ n+1 := by
    apply le_trans _ (e₀.trans edge₁)
    norm_num [Cutpoints.edge,show (4096:ℝ)/128=(32:ℕ) by norm_num,Real.rpow_natCast]
  have eqn : Cutpoints.edge (e+127:ℕ) = Cutpoints.edge e * Cutpoints.edge (127:ℕ) := by
    simp only [Cutpoints.edge,Nat.cast_add,Nat.cast_ofNat,add_div,Real.rpow_add (by norm_num : (0:ℝ)<2)]
  rw [eqn]
  have enon : 0 ≤ Cutpoints.edge (127:ℕ) := by unfold Cutpoints.edge; positivity
  apply (mul_le_mul edge₁ edge₂ enon npos).trans
  unfold H
  linarith

/-- Actual first-volume row, seeded directly from the certified fractional
powers at the dyadic lower endpoint. -/
def row (e : ℕ) (bs : Bins) : Table :=
  run Grid.Q (e+127+512) (fun s => Grid.upper ((s:ℤ)-(e+127:ℕ))) bs

theorem row_sound (e n : ℕ) (bs : Bins) (he : 4096 ≤ e) (low : 2^e ≤ (n+1)^128)
    (hn : (bs.flatMap Prod.snd).Nodup)
    (good : ∀ c∈bs, 0<c.1 ∧ ∀ p∈c.2, p.Prime ∧ p^128 ≤ 2^c.1) :
    Sound Grid.Q n (e+127+512) (contents bs) (row e bs) := by
  have hQ : 0<Grid.Q := by norm_num [Grid.Q]
  exact run_sound bs hQ (seed_sound _ hQ
    (fun _ _ _ _ hs => grid_ratio hs (row_height he low))) hn good

end LegendreP2.FiniteSieve
