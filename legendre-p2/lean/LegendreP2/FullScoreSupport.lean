module

public import LegendreP2.ScoredSieveMarkMass
public import LegendreP2.RosserShortAxis
public import LegendreP2.NestedGeometry
public import LegendreP2.FullScoreBoxes

@[expose] public section

namespace LegendreP2.FullScore
open Rosser ScoredSieve ScoredSieve.Design Real
noncomputable section

/-- No tested layer has rank zero. A positive rank is the least admissible
integer threshold, including the strict inequality at that layer. -/
def addRank (s t : ℕ) := if t=0 then 0 else s+t

def rank (score : ℕ→ℕ) (b : Bool) : List ℕ→ℕ
  | [] => 0
  | p::xs => max (if b then 3*score p+1 else 0) (addRank (score p) (rank score (!b) xs))

theorem rank_cons {f : ℕ→ℕ} {b : Bool} {j p : ℕ} {xs : List ℕ} :
    rank f b (p::xs)≤j ↔ (b=true→3*f p<j) ∧ rank f (!b) xs≤j-f p := by
  have shift (a h : ℕ) : addRank a h≤j ↔ h≤j-a := by
    by_cases hz : h=0
    · simp [addRank,hz]
    · simp [addRank,hz];omega
  rw [rank,max_le_iff,shift]
  cases b <;> simp <;> omega

/-- Full equivalence, including the saturated level zero and the last
unchecked prime. In particular the program's monomials contain exactly the
descending subsequences passing the manuscript's three-score test. -/
theorem monomials_exact (f : ℕ→ℕ) (ss : List SieveStep)
    (labels : ∀s∈ss,s.score=f s.prime)
    (plain : ∀s∈ss,∀j,s.clearLower j=false) (b : Bool) (j : ℕ) (xs : List ℕ) :
    xs∈monomials ss b j ↔ xs.Sublist (ss.map SieveStep.prime) ∧ rank f b xs≤j :=by
  induction ss generalizing b j xs with
  | nil => cases b <;> cases xs <;> simp [monomials,rank]
  | cons s ss ih =>
    have l :=labels s List.mem_cons_self
    have c:=plain s List.mem_cons_self j
    have tail:=ih (fun t ht=>labels t (List.mem_cons_of_mem _ ht)) (fun t ht=>plain t (List.mem_cons_of_mem _ ht))
    have zero (b : Bool) (j : ℕ) : ([]:List ℕ)∈monomials ss b j:=(tail b j []).mpr ⟨List.nil_sublist _,Nat.zero_le _⟩
    cases xs with
    | nil =>
      cases b <;> simp [monomials,c,zero,rank] <;> split <;> simp [zero]
    | cons p ps =>
      cases b with
      | false =>
        simp only [monomials,c,Bool.false_eq_true,if_false,List.mem_append,List.mem_map,List.map_cons,
          List.cons.injEq,List.cons_sublist_cons',tail,rank_cons,Bool.not_false,false_implies,true_and]
        constructor
        · rintro (⟨hx,hr⟩ | ⟨ys,⟨hy,hr⟩,eq,hys⟩)
          · exact ⟨Or.inl hx,hr⟩
          · subst ys;subst p;exact ⟨Or.inr ⟨rfl,hy⟩,l ▸ hr⟩
        · rintro ⟨hx|⟨eq,hy⟩,hr⟩
          · exact Or.inl ⟨hx,hr⟩
          · subst p;exact Or.inr ⟨ps,⟨hy,l ▸ hr⟩,rfl,rfl⟩
      | true =>
        by_cases gate : 3*s.score<j
        · simp only [monomials,gate,if_true,List.mem_append,List.mem_map,List.map_cons,
            List.cons.injEq,List.cons_sublist_cons',tail,rank_cons,Bool.not_true,true_implies]
          constructor
          · rintro (⟨hx,hr⟩ | ⟨ys,⟨hy,hr⟩,eq,hys⟩)
            · exact ⟨Or.inl hx,hr⟩
            · subst ys;subst p;exact ⟨Or.inr ⟨rfl,hy⟩,l ▸ gate,l ▸ hr⟩
          · rintro ⟨hx|⟨eq,hy⟩,hg,hr⟩
            · exact Or.inl ⟨hx,hg,hr⟩
            · subst p;exact Or.inr ⟨ps,⟨hy,l ▸ hr⟩,rfl,rfl⟩
        · simp only [monomials,gate,if_false,List.map_cons,List.cons_sublist_cons',tail,
            rank_cons,Bool.not_true,true_implies]
          constructor
          · rintro ⟨hx,hr⟩;exact ⟨Or.inl hx,hr⟩
          · rintro ⟨hx|⟨eq,hy⟩,hg,hr⟩
            · exact ⟨hx,hg,hr⟩
            · subst p;exact (gate (l ▸ hg)).elim

private theorem score_bound (p : ℕ) (hp : p.Prime) :
    (p:ℝ)≤exp (delta*(CompletePrimes.score p)):=by
  have h:=(DyadicRosserSchedule.score_iff hp.pos).mp (le_refl (CompletePrimes.score p))
  have e : ((p:ℝ)^4)≤(2:ℝ)^(CompletePrimes.score p):=by exact_mod_cast h
  apply (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (exp_pos _).le (by decide : 4≠0)).mp
  rw [←exp_nat_mul]
  unfold delta
  push_cast
  rw [show (4:ℝ)*(log 2/4*(CompletePrimes.score p))=(CompletePrimes.score p:ℝ)*log 2 by ring,exp_nat_mul,exp_log (by norm_num)]
  exact e

/-- Every scored monomial satisfies the real Rosser support inequalities
used by the double-ended splitter. The proof permits negative remaining
budget in the last unchecked step. -/
theorem rank_real {D : ℝ} {P j : ℕ} {b : Bool} {xs : List ℕ}
    (pp : 0<P) (available : (P:ℝ)*exp (delta*j)≤D)
    (primes : ∀p∈xs,p.Prime) (passes : rank CompletePrimes.score b xs≤j) :
    NestedGeometry.supported D P b xs :=by
  induction xs generalizing b j P with
  | nil=>trivial
  | cons p xs ih=>
    obtain ⟨gate,rest⟩:=rank_cons.mp passes
    let a:=CompletePrimes.score p
    have prime:=primes p List.mem_cons_self
    have pe:=score_bound p prime
    have safe :=fun q hq=>primes q (List.mem_cons_of_mem _ hq)
    refine ⟨?_,?_⟩
    · intro h
      have level:=gate h
      change 3*a<j at level
      have powers:=(pow_le_pow_left₀ (Nat.cast_nonneg p) pe 3)
      rw [←exp_nat_mul] at powers
      have strict : 3*(delta*a)<delta*j:=by
        have hn : (3:ℝ)*a<j:=by exact_mod_cast level
        nlinarith only [mul_lt_mul_of_pos_left hn delta_pos]
      exact (mul_lt_mul_of_pos_left (powers.trans_lt (exp_lt_exp.mpr strict)) (by exact_mod_cast pp)).trans_le available
    · by_cases fits : a≤j
      · apply ih (j:=j-a) (Nat.mul_pos pp prime.pos) _ safe rest
        push_cast [Nat.cast_sub fits]
        calc
          _≤(P:ℝ)*exp (delta*a)*exp (delta*((j:ℝ)-a)):=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left pe (Nat.cast_nonneg _)) (exp_pos _).le
          _=P*exp (delta*j):=by rw [mul_assoc,←exp_add];congr 2;ring
          _≤_:=available
      · have rz : rank CompletePrimes.score (!b) xs=0:=by change _≤j-a at rest;omega
        have inactive : (!b)=true:=by cases b <;> simp_all <;> omega
        cases xs with
        | nil=>trivial
        | cons q qs=>rw [inactive] at rz;simp [rank] at rz

end
end LegendreP2.FullScore
