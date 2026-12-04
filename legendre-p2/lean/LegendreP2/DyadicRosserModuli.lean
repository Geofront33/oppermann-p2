module

public import LegendreP2.DyadicMarkedRectangle

@[expose] public section

namespace LegendreP2.Rosser
open Finset
noncomputable section

/-- Each branch of a Rosser polynomial contributes a different modulus:
the branches taking the current prime have that divisor, the others do not. -/
theorem moduli_nodup {ss : List SieveStep} (pr : ∀v∈ss,v.prime.Prime)
    (nd : (ss.map SieveStep.prime).Nodup) (u : Bool) (j : ℕ) :
    ((monomials ss u j).map List.prod).Nodup := by
  induction ss generalizing u j with
  | nil => cases u <;> simp [monomials]
  | cons s ss ih =>
    have prime := pr s List.mem_cons_self
    have tail v (h : v∈ss) := pr v (List.mem_cons_of_mem _ h)
    obtain ⟨fresh,tailnd⟩ := List.nodup_cons.mp nd
    have join (a b : Bool) (j k : ℕ) :
        (((monomials ss a j) ++ (monomials ss b k).map (s.prime::·)).map List.prod).Nodup := by
      have maps : (((monomials ss b k).map (s.prime::·)).map List.prod) =
          (((monomials ss b k).map List.prod).map (s.prime*·)) := by simp [List.map_map,Function.comp_def]
      rw [List.map_append,maps,List.nodup_append']
      refine ⟨ih tail tailnd a j, (ih tail tailnd b k).map (fun _ _ h=>Nat.eq_of_mul_eq_mul_left prime.pos h),?_⟩
      intro x hx hx'
      obtain ⟨xs,hxs,rfl⟩ := List.mem_map.mp hx
      obtain ⟨y,_,ey⟩ := List.mem_map.mp hx'
      have div : s.prime∣xs.prod := ⟨y,ey.symm⟩
      obtain ⟨p,hp,dvd⟩ := prime.prime.dvd_prod_iff.mp div
      have member := (monomial_sublist hxs).subset hp
      obtain ⟨v,hv,ev⟩ := List.mem_map.mp member
      have pp : p.Prime := ev ▸ tail v hv
      have e := (Nat.prime_dvd_prime_iff_eq prime pp).mp dvd
      exact fresh (e ▸ member)
    cases u with
    | true =>
      by_cases g : 3*s.score<j
      · simpa only [monomials,g,if_true] using join true false j (j-s.score)
      · simpa only [monomials,g,if_false] using ih tail tailnd true j
    | false =>
      by_cases g : s.clearLower j
      · simp [monomials,g]
      · simpa only [monomials,g,Bool.false_eq_true,if_false] using join false true j (j-s.score)

/-- On its support the Rosser coefficient is the parity of the number of
distinct prime factors. -/
def modulusSign (d : ℕ) : ℝ := (-1:ℝ)^d.primeFactors.card

theorem modulusSign_prod {ss : List SieveStep} (pr : ∀v∈ss,v.prime.Prime)
    (nd : (ss.map SieveStep.prime).Nodup) {u : Bool} {j : ℕ} {xs : List ℕ}
    (hx : xs∈monomials ss u j) : modulusSign xs.prod=(-1:ℝ)^xs.length := by
  have sub := monomial_sublist hx
  have nodup := sub.nodup nd
  have prime (p : ℕ) (hp : p∈xs.toFinset) : p.Prime := by
    obtain ⟨v,hv,e⟩ := List.mem_map.mp (sub.subset (List.mem_toFinset.mp hp))
    exact e ▸ pr v hv
  have prod : ∏p∈xs.toFinset,p=xs.prod := by simpa using List.prod_toFinset id nodup
  rw [modulusSign,←prod,Nat.primeFactors_prod prime,List.toFinset_card_of_nodup nodup]

theorem abs_modulusSign (d : ℕ) : |modulusSign d|=1 := by simp [modulusSign,abs_pow]

theorem modulusSign_sq (d : ℕ) : modulusSign d^2=1 := by
  rw [←sq_abs,abs_modulusSign,one_pow]

def moduli (ss : List SieveStep) (u : Bool) (j : ℕ) : Finset ℕ :=
  ((monomials ss u j).map List.prod).toFinset

theorem mem_moduli {ss : List SieveStep} {u : Bool} {j d : ℕ} :
    d∈moduli ss u j ↔ ∃xs∈monomials ss u j,xs.prod=d := by simp [moduli]

theorem sum_moduli (ss : List SieveStep) (pr : ∀v∈ss,v.prime.Prime)
    (nd : (ss.map SieveStep.prime).Nodup) (u : Bool) (j : ℕ) (f : ℕ→ℝ) :
    ∑d∈moduli ss u j,modulusSign d*f d =
      ((monomials ss u j).map (fun xs=>(-1:ℝ)^xs.length*f xs.prod)).sum := by
  rw [moduli,List.sum_toFinset _ (moduli_nodup pr nd u j),List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro xs hx
  simp only [Function.comp_apply,modulusSign_prod pr nd hx]

end
end LegendreP2.Rosser
