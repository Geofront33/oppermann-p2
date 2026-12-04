module

public import LegendreP2.NestedSlots

@[expose] public section

namespace LegendreP2.NestedGeometry

noncomputable section
open scoped BigOperators Classical

def exponent (X : ℝ) (p : ℕ) := Real.log p/Real.log X

/-- The paper's three choices: the base lower and upper sieves and a marked
upper sieve. In the marked case the upper-state flag is forced. -/
def paperAxes (X : ℝ) (marked upper : Bool) : Axes X marked where
  ordinary q := Real.exp 15 ≤ q ∧ (q:ℝ)<X^u
  mark p := if marked then X^u ≤ (p:ℝ) ∧ (p:ℝ)<X^vmax else p=1
  strict q p hq hp b := by
    rw [b,if_pos rfl] at hp
    exact_mod_cast hq.2.trans_le hp.1
  level p := if marked then X^(min G (2*beta-exponent X p))/(p:ℝ) else X^G
  checked := marked || upper

/-- Membership of an original (mark, ordinary modulus) in the actual Rosser
support, stated directly through the prime factorization of the modulus. -/
def Source (X : ℝ) (b upper : Bool) (p d : ℕ) : Prop :=
  let w := paperAxes X b upper
  0<d ∧ (b=true → p.Prime) ∧ w.mark p ∧
    (∀ q ∈ factors d, w.ordinary q) ∧ (factors d).Pairwise (· > ·) ∧
    supported (w.level p) 1 w.checked (factors d)

theorem paper_level {X : ℝ} (hX : 1<X) (b upper : Bool) {p : ℕ}
    (prime : b=true → p.Prime) (mark : (paperAxes X b upper).mark p) :
    Level X p ((paperAxes X b upper).level p) ((paperAxes X b upper).checked) := by
  cases b with
  | false => exact .base mark rfl
  | true =>
    have hp : (0:ℝ)<p := by exact_mod_cast (prime rfl).pos
    have hlog := Real.log_pos hX
    have hx := zero_lt_one.trans hX
    have t_eq : X^(exponent X p)=(p:ℝ) := by
      rw [Real.rpow_def_of_pos hx,exponent]
      convert Real.exp_log hp using 2
      field_simp
    obtain ⟨lo,hi⟩ := mark
    have e₁ : u ≤ exponent X p := by
      apply (le_div_iff₀ hlog).mpr
      simpa [Real.log_rpow hx] using Real.log_le_log (Real.rpow_pos_of_pos hx _) lo
    have e₂ : exponent X p ≤ vmax := by
      apply (div_le_iff₀ hlog).mpr
      simpa [Real.log_rpow hx] using Real.log_le_log hp hi.le
    exact .marked (exponent X p) rfl t_eq.symm ⟨e₁,e₂⟩ rfl

private theorem factors_allprime {d q : ℕ} (hq : q ∈ factors d) : q.Prime :=
  Nat.prime_of_mem_primeFactorsList (List.mem_reverse.mp hq)

theorem source_geometry {X : ℝ} (hX : 1<X) {b upper : Bool} {p d : ℕ}
    (source : Source X b upper p d) :
    ∃ z : Routed (X^(alpha/3)) b, (paperAxes X b upper).accepts z ∧ z.p=p ∧ z.xs.prod=d ∧
      ∀ M L : ℕ, M≤z.coords.1 → L≤z.coords.2 →
        (M:ℝ)*L ≤ X^G ∧ (M:ℝ) ≤ X^(alpha+u) ∧
        ((M:ℝ)*L)*M ≤ X^(4*alpha/3+G) ∧
        ((M:ℝ)*L)*(max M L:ℕ) ≤ (X^beta)^2 ∧ (L:ℝ) ≤ X^vmax := by
  obtain ⟨hd,pr,mp,op,ord,supp⟩ := source
  let w := paperAxes X b upper
  have lev := paper_level hX b upper pr mp
  have pos : ∀ q ∈ factors d, 1≤q := fun q h => (factors_allprime h).one_le
  have cap : ∀ q ∈ factors d, (q:ℝ) ≤ X^u := fun q h => (op q h).2.le
  obtain ⟨v,route,geo⟩ := paper_geometry hX lev supp ord pos cap
  have pflag : if b then p.Prime ∧ ∀ q ∈ factors d,q<p else p=1 := by
    cases b with
    | false => exact mp
    | true => exact ⟨pr rfl,fun q h => (paperAxes X true upper).strict q p (op q h) mp rfl⟩
  let z : Routed (X^(alpha/3)) b := ⟨factors d,p,ord,(fun _ h => factors_allprime h),pflag,v,route⟩
  refine ⟨z,⟨mp,op,supp⟩,rfl,?_,geo⟩
  exact (List.prod_reverse ..).trans (Nat.prod_primeFactorsList hd.ne')

/-- Source rows are exactly the disjoint cells. The mark and ordinary
divisor are recovered solely from the dyadic coordinates. -/
theorem source_iff_cells {X : ℝ} (hX : 1<X) (b upper : Bool) (p d : ℕ) :
    Source X b upper p d ↔ ∃ k m l, (paperAxes X b upper).cell (X^(alpha/3)) k m l ∧
      readPair b (m,l)=(p,d) := by
  let w := paperAxes X b upper
  constructor
  · intro h
    obtain ⟨z,acc,hp,hd,_⟩ := source_geometry hX h
    exact ⟨z.slot,z.coords.1,z.coords.2,z.cell w acc,by simpa [hp,hd] using z.readPair_coords⟩
  · rintro ⟨k,m,l,hcell,read⟩
    obtain ⟨z,acc,co,tag⟩ := (w.cell_iff ..).mp hcell
    rw [← co,z.readPair_coords] at read
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj read
    have prime : b=true → z.p.Prime := by rintro rfl; exact z.mark.1
    have factors := factors_prod z.ord z.primes
    obtain ⟨mk,op,supp⟩ := acc
    unfold Source
    rw [factors]
    exact ⟨prod_pos (fun q h => (z.primes q h).one_le),prime,mk,op,z.ord,supp⟩

end
end LegendreP2.NestedGeometry
