module

public import LegendreP2.DyadicRosserModuli
public import Mathlib.Data.List.Induction

@[expose] public section

namespace LegendreP2.Rosser
noncomputable section

/-- Recover the first selected prime and the exact list left for later
selections. Zeroed lower states contribute no list. -/
private theorem take_first {ss : List SieveStep} {xs : List ℕ} {p j : ℕ} {u : Bool}
    (h : p::xs∈monomials ss u j) :
    ∃pre s tail,ss=pre++s::tail ∧ s.prime=p ∧
      xs∈monomials tail (!u) (j-s.score) ∧ (u=true → 3*s.score<j) := by
  induction ss with
  | nil => cases u <;> simp [monomials] at h
  | cons s ss ih =>
    have skip (sk : p::xs∈monomials ss u j) : ∃pre z tail,s::ss=pre++z::tail ∧ z.prime=p ∧
        xs∈monomials tail (!u) (j-z.score) ∧ (u=true → 3*z.score<j) := by
      obtain ⟨pre,z,tail,eq,other⟩:=ih sk
      exact ⟨s::pre,z,tail,congrArg (s::·) eq,other⟩
    have incl (g : u=true → 3*s.score<j) (mem : p::xs ∈(monomials ss (!u) (j-s.score)).map (s.prime::·)) :
        ∃pre z tail,s::ss=pre++z::tail ∧ z.prime=p ∧
          xs∈monomials tail (!u) (j-z.score) ∧ (u=true → 3*z.score<j) := by
      obtain ⟨ys,hy,eq⟩:=List.mem_map.mp mem
      obtain ⟨ep,es⟩:=List.cons.inj eq
      exact ⟨[],s,ss,rfl,ep,es ▸ hy,g⟩
    cases u with
    | false =>
      by_cases cleared : s.clearLower j
      · simp [monomials,cleared] at h
      · simp only [monomials,cleared,if_false,Bool.false_eq_true,List.mem_append] at h
        exact h.elim skip (incl (by simp))
    | true =>
      by_cases gate : 3*s.score<j
      · simp only [monomials,gate,if_true,List.mem_append] at h
        exact h.elim skip (incl (fun _=>gate))
      · exact skip (by simpa [monomials,gate] using h)

private theorem pair_prefix {ss pre tail : List SieveStep} {s : SieveStep}
    {rel : SieveStep→SieveStep→Prop} (ord : ss.Pairwise rel) (eq : ss=pre++s::tail) :
    (∀z∈tail,rel s z) ∧ tail.Pairwise rel := by
  rw [eq,List.pairwise_append] at ord
  exact List.pairwise_cons.mp ord.2.1

/-- The last one or two selected primes enforce a reserve factor.
The two local inequalities specialize to 4 for all primes and 8 for
odd primes. -/
private theorem product_limit (xs : List ℕ) {m : ℕ} :
    ∀{ss : List SieveStep} {j : ℕ},ss.Pairwise (fun a b=>b.prime<a.prime ∧ b.score≤a.score) →
    (∀s∈ss,s.prime^4≤2^s.score) → xs∈monomials ss true j → xs≠[] →
    (∀p∈xs,m≤p^2) → (∀p∈xs,∀q∈xs,q<p → m*q≤p^2) → (m*xs.prod)^4<2^j := by
  induction xs using List.twoStepInduction with
  | nil => intros;contradiction
  | singleton p =>
    intro ss j _ cap mem _ one _
    obtain ⟨pre,s,tail,eq,ep,_,gate⟩:=take_first mem
    have cs:=cap s (eq ▸ by simp)
    rw [ep] at cs
    have sq:=Nat.mul_le_mul_right p (one p (by simp))
    simp only [List.prod_cons,List.prod_nil,mul_one]
    calc
      _ ≤ (p^2*p)^4 := Nat.pow_le_pow_left sq _
      _ = (p^4)^3 := by ring
      _ ≤ (2^s.score)^3 := Nat.pow_le_pow_left cs _
      _ = 2^(3*s.score) := by rw [←pow_mul,Nat.mul_comm]
      _ < _ := Nat.pow_lt_pow_right (by decide) (gate rfl)
  | cons_cons p q xs ih _ =>
    intro ss j order cap mem _ one pair
    obtain ⟨pre,s,tail,eq,ep,next,gate⟩:=take_first mem
    obtain ⟨back,t,steps,eq',et,rest,_⟩:=take_first next
    have ⟨head,ord₁⟩:=pair_prefix order eq
    have ord₂:=(pair_prefix ord₁ eq').2
    have st : t∈tail:=eq' ▸ by simp
    have ⟨sm,sc⟩:=head t st
    rw [ep,et] at sm
    have ins (z : SieveStep) (hz : z∈tail) : z∈ss := eq ▸ by simp [hz]
    have sub (z : SieveStep) (hz : z∈steps) : z∈tail := eq' ▸ by simp [hz]
    have ps:=cap s (eq ▸ by simp)
    have qs:=cap t (ins t st)
    rw [ep] at ps
    rw [et] at qs
    have gt:=gate rfl
    cases xs with
    | nil =>
      have pair':=pair p (by simp) q (by simp) sm
      simp only [List.prod_cons,List.prod_nil,mul_one]
      calc
        _ = ((m*q)*p)^4 := by ring
        _ ≤ (p^2*p)^4 := Nat.pow_le_pow_left (Nat.mul_le_mul_right p pair') _
        _ = (p^4)^3 := by ring
        _ ≤ (2^s.score)^3 := Nat.pow_le_pow_left ps _
        _ = 2^(3*s.score) := by rw [←pow_mul,Nat.mul_comm]
        _ < _ := Nat.pow_lt_pow_right (by decide) gt
    | cons a ls =>
      have h:=ih ord₂ (fun z hz=>cap z (ins z (sub z hz))) rest (by simp)
        (fun x hx=>one x (by simp [hx])) (fun x hx y hy=>pair x (by simp [hx]) y (by simp [hy]))
      have ss' : s.score+t.score+(j-s.score-t.score)=j := by omega
      calc
        _ = (p^4*q^4)*(m*(a::ls).prod)^4 := by simp only [List.prod_cons];ring
        _ < (2^s.score*2^t.score)*2^(j-s.score-t.score) :=
          Nat.mul_lt_mul_of_le_of_lt (Nat.mul_le_mul ps qs) h (by positivity)
        _ = _ := by rw [←pow_add,←pow_add,ss']

theorem upper_modulus_limit {ss : List SieveStep} {j d : ℕ}
    (ordered : ss.Pairwise (fun a b=>b.prime<a.prime ∧ b.score≤a.score))
    (pr : ∀s∈ss,s.prime.Prime) (cost : ∀s∈ss,s.prime^4≤2^s.score)
    (mem : d∈moduli ss true j) (unit : d≠1) :
    (4*d)^4<2^j ∧ (Odd d → (8*d)^4<2^j) := by
  obtain ⟨xs,hx,eq⟩:=mem_moduli.mp mem
  subst d
  have ne : xs≠[] := by rintro rfl;exact unit rfl
  have allp (p : ℕ) (hp : p∈xs) : p.Prime := by
    obtain ⟨s,hs,rfl⟩:=List.mem_map.mp ((monomial_sublist hx).subset hp)
    exact pr s hs
  constructor
  · apply product_limit xs ordered cost hx ne
    · intro p hp;have :=(allp p hp).two_le;nlinarith
    · intro p hp q hq lt
      have :=(allp q hq).two_le
      by_cases small : p≤3
      · interval_cases p <;> omega
      · nlinarith [Nat.mul_le_mul_left p lt.le]
  · intro odd
    have neq (p : ℕ) (hp : p∈xs) : p≠2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr (List.dvd_prod hp))
    apply product_limit xs ordered cost hx ne
    · intro p hp
      have hp2:=(allp p hp).two_le
      have hp3:=neq p hp
      have bound : 3≤p := by omega
      nlinarith only [Nat.pow_le_pow_left bound 2]
    · intro p hp q hq lt
      have q2:=(allp q hq).two_le
      have q3:=neq q hq
      by_cases small : p<8
      · have pp:=allp p hp
        have qp:=allp q hq
        interval_cases p <;> interval_cases q <;> norm_num at *
      · nlinarith [Nat.mul_le_mul_left p lt.le]

end
end LegendreP2.Rosser
