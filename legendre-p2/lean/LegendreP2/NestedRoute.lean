module

public import LegendreP2.NestedCuts

@[expose] public section

namespace LegendreP2.NestedGeometry

noncomputable section
open scoped Classical

/-- Unique first crossing when a list is scanned from either end. -/
def firstCross (T : ℝ) (P : ℕ) : List ℕ → Option (List ℕ × ℕ × List ℕ)
  | [] => none
  | q::qs =>
    if T ≤ (P:ℝ)*q then some ([],q,qs)
    else (firstCross T (P*q) qs).map (fun v => (q::v.1,v.2))

theorem firstCross_of_split (T : ℝ) (P : ℕ) (s : List ℕ) (q : ℕ) (t : List ℕ)
    (pos : ∀ r ∈ s, 1 ≤ r) (before : (P:ℝ)*s.prod < T) (crossed : T ≤ (P:ℝ)*s.prod*q) :
    firstCross T P (s++q::t)=some (s,q,t) := by
  induction s generalizing P with
  | nil => simpa [firstCross] using (show (T ≤ (P:ℝ)*q) by simpa using crossed)
  | cons r s ih =>
    have hpos := fun z hz => pos z (List.mem_cons_of_mem _ hz)
    have hp : (1:ℝ) ≤ s.prod := by exact_mod_cast prod_pos hpos
    have early : ¬T ≤ (P:ℝ)*r := by
      simp only [List.prod_cons,Nat.cast_mul] at before
      nlinarith only [before,mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ (P:ℝ)*r)]
    simp only [List.cons_append,firstCross,if_neg early]
    rw [ih (P*r) hpos (by simpa [mul_assoc] using before) (by simpa [mul_assoc] using crossed)]
    rfl

/-- Deterministic inverse check for a candidate Rosser row assignment. -/
def selection (A : ℝ) (xs : List ℕ) : Option (List ℕ × List ℕ × List ℕ) :=
  if (xs.prod:ℝ)<A^3 then some (xs,[],[])
  else do
    let (s,q,t) ← firstCross (A^3) 1 xs
    if (q:ℝ) ≤ A ∨ (s.prod:ℝ) ≤ A^2 then return (s++[q],t,[])
    else
      let (z,r,y) ← firstCross (A^3) s.prod (q::t).reverse
      return (s,y.reverse,r::z.reverse)

private theorem large_of_cross {xs s t : List ℕ} {q : ℕ} {T : ℝ}
    (h : xs=s++q::t) (crossed : T ≤ (s.prod:ℝ)*q) (pos : ∀ r ∈ xs, 1 ≤ r) :
    ¬ (xs.prod:ℝ)<T := by
  have hp : (1:ℝ) ≤ t.prod := by exact_mod_cast prod_pos (fun r hr => pos r (by simp [h,hr]))
  rw [h,List.prod_append,List.prod_cons,Nat.cast_mul,Nat.cast_mul]
  nlinarith only [crossed,mul_le_mul_of_nonneg_left hp (by positivity : 0≤(s.prod:ℝ)*q)]

theorem Route.deterministic {xs : List ℕ} {v : Pieces xs} {A : ℝ} (rt : Route A v)
    (pos : ∀ r ∈ xs, 1 ≤ r) : selection A xs=some (v.pre,v.mid,v.suf) := by
  cases rt with
  | small h pre mid suf => simp only [selection,if_pos h,pre,mid,suf]
  | front s q pre suf before crossed hs =>
    have hx : xs=s++q::v.mid := by simpa [pre,suf] using v.join
    have hn := large_of_cross hx crossed pos
    have run := firstCross_of_split (A^3) 1 s q v.mid
      (fun r hr => pos r (by simp [hx,hr])) (by simpa using before) (by simpa using crossed)
    rw [← hx] at run
    rw [selection,if_neg hn,run]
    change (if (q:ℝ) ≤ A ∨ (s.prod:ℝ) ≤ A^2 then _ else _) = _
    rw [if_pos hs,pre,suf]; rfl
  | ends q r t z rest suf size before crossed large lastBefore lastAfter =>
    have hx : xs=v.pre++q::t := by simpa [List.append_assoc,rest] using v.join
    have hn := large_of_cross hx crossed pos
    have run := firstCross_of_split (A^3) 1 v.pre q t
      (fun r hr => pos r (by rw [hx]; simp [hr])) (by simpa using before) (by simpa using crossed)
    rw [← hx] at run
    have rev : (q::t).reverse=z.reverse++r::v.mid.reverse := by
      have h := congrArg List.reverse rest.symm
      simpa [suf] using h
    have zpos : ∀ e ∈ z.reverse, 1 ≤ e := by
      intro e he
      have hz : e∈z := List.mem_reverse.mp he
      have hj : e∈v.suf := by rw [suf]; simp [hz]
      have hs : e ∈ v.pre++v.mid++v.suf := List.mem_append_right _ hj
      exact pos e (v.join ▸ hs)
    have back := firstCross_of_split (A^3) v.pre.prod z.reverse r v.mid.reverse zpos
      (by simpa using lastBefore) (by simpa using lastAfter)
    rw [← rev] at back
    have hfront : ¬ ((q:ℝ)≤A ∨ (v.pre.prod:ℝ) ≤ A^2) := not_or.mpr ⟨large.1.not_ge,large.2.not_ge⟩
    rw [selection,if_neg hn,run]
    change (if (q:ℝ) ≤ A ∨ (v.pre.prod:ℝ) ≤ A^2 then _ else _) = _
    rw [if_neg hfront,back,suf]; simp

/-- Two factorizations cannot assign the same ordered divisor twice. -/
theorem Route.unique {xs : List ℕ} {v w : Pieces xs} {A : ℝ}
    (rv : Route A v) (rw : Route A w) (pos : ∀ r ∈ xs, 1 ≤ r) : v=w := by
  have he := Option.some.inj ((rv.deterministic pos).symm.trans (rw.deterministic pos))
  obtain ⟨a,b,c,ha⟩ := v
  obtain ⟨a',b',c',hb⟩ := w
  simpa using he

end
end LegendreP2.NestedGeometry
