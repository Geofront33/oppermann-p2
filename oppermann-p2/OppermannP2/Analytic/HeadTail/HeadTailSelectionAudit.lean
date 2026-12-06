import OppermannP2.Analytic.HeadTail.HeadTailPhysicalAudit
import OppermannP2.Analytic.HeadTail.PrefixSplitAudit
import OppermannP2.Analytic.ScoreSieveWordMasks

/-! A deterministic selector for conservation of the shifted sieve
remainder, independent of the terminal scores and the common shift. -/

namespace OppermannP2.HeadTailSelection

open Real Finset ScoreSieveScoreGeometry
open ScoreSieveShiftedAssembly ScoreSievePhysicalFootprint
open ScoreSievePhysicalAxes ScoreSievePhysical
open EulerScoreLaw (delta charge)
open TentTailCount

noncomputable section

/-- The shortest suffix after the head is a prefix of the reversed word. -/
def lengthAt (target : ℝ) (head : ℕ) (rest : List ℕ) : ℕ :=
  (PrefixSplit.takeTo (target - eulerCharge head) (rest.reverse.map eulerCharge)).length

def rowWord (mark cap : ℝ) (xs : List ℕ) : List ℕ :=
  if mark + scoreSum eulerCharge xs ≤ cap then []
  else match xs with
    | [] => []
    | head :: rest =>
        head :: (rest.reverse.take (lengthAt (mark+scoreSum eulerCharge xs-cap) head rest)).reverse

theorem row_sublist (mark cap : ℝ) (xs : List ℕ) : (rowWord mark cap xs).Sublist xs := by
  unfold rowWord
  split
  · exact List.nil_sublist _
  · cases xs with
    | nil => exact List.Sublist.refl _
    | cons q qs =>
      apply List.Sublist.cons_cons
      simpa only [List.reverse_reverse] using
        (List.take_sublist (lengthAt (mark+scoreSum eulerCharge (q::qs)-cap) q qs) qs.reverse).reverse

private theorem charge_nonneg (p : ℕ) : 0 ≤ eulerCharge p := by
  change 0 ≤ delta*(charge p:ℝ)
  unfold charge
  positivity

/-- Any list decomposition meeting the local stop tests picks exactly the
same short word as the selector. -/
theorem row_of_route {mark cap : ℝ} {xs : List ℕ} {parts : Pieces xs}
    (route : HeadTailPhysical.Route mark cap parts) : rowWord mark cap xs = parts.pre ++ parts.suf := by
  cases route with
  | long_only fits hp _ hs => rw [rowWord.eq_def, ite_eq_left fits, hp, hs, List.nil_append]
  | split exceeds chosen =>
    rw [rowWord.eq_def, ite_eq_right exceeds.not_ge]
    cases chosen with
    | empty word hp hs => simp [word,hp,hs]
    | head q hp hs reaches =>
      have join := parts.join
      rw [hp,hs,List.append_nil,List.singleton_append] at join
      have stop : mark+scoreSum eulerCharge (q::parts.mid)-cap-eulerCharge q ≤ 0 := by
        rw [join] at reaches
        linarith only [reaches]
      have none : (PrefixSplit.takeTo (mark+scoreSum eulerCharge (q::parts.mid)-cap-eulerCharge q)
          (parts.mid.reverse.map eulerCharge)) = [] := by
        cases parts.mid.reverse.map eulerCharge with
        | nil => rfl
        | cons _ _ => rw [PrefixSplit.takeTo, ite_eq_left stop]
      rw [hp, hs, List.append_nil]
      conv_lhs => rw [join]
      change q :: (parts.mid.reverse.take (lengthAt _ q parts.mid)).reverse = [q]
      unfold lengthAt
      rw [none]
      rfl
    | tail q pivot tail hp hs before reaches =>
      have join := parts.join
      rw [hp,hs,List.singleton_append] at join
      let target := mark+scoreSum eulerCharge xs-cap-eulerCharge q
      have stopBefore : (tail.reverse.map eulerCharge).sum < target := by
        change scoreSum eulerCharge tail.reverse < target
        rw [scoreSum_reverse]
        dsimp only [target]
        linarith only [before]
      have stopAt : target ≤ ((tail.reverse++[pivot]).map eulerCharge).sum := by
        change target ≤ scoreSum eulerCharge (tail.reverse++[pivot])
        simp only [scoreSum_append,scoreSum_reverse,scoreSum_cons,scoreSum_nil,add_zero]
        dsimp only [target]
        linarith only [reaches]
      have stopWord : PrefixSplit.takeTo target
          (((tail.reverse++[pivot]).map eulerCharge) ++ parts.mid.reverse.map eulerCharge) =
          (tail.reverse++[pivot]).map eulerCharge := by
        apply (PrefixSplit.prefix_eq_iff (fun a ha => ?_)).2
        · exact Or.inr (Or.inr ⟨tail.reverse.map eulerCharge,eulerCharge pivot,
            by rw [List.map_append]; rfl,stopBefore,stopAt⟩)
        · obtain ⟨a,_,rfl⟩ := List.mem_map.mp ha
          exact charge_nonneg a
      have length : lengthAt (mark+scoreSum eulerCharge xs-cap) q (parts.mid++pivot::tail) =
          (tail.reverse++[pivot]).length := by
        unfold lengthAt
        change (PrefixSplit.takeTo target ((parts.mid++pivot::tail).reverse.map eulerCharge)).length = _
        simp only [List.reverse_append,List.reverse_cons,List.map_append] at stopWord ⊢
        rw [stopWord]
        simp only [List.length_append,List.length_map]
      have taken : ((parts.mid++pivot::tail).reverse.take (tail.reverse++[pivot]).length).reverse =
          pivot::tail := by
        simp only [List.reverse_append,List.reverse_cons]
        rw [List.take_left,List.reverse_append,List.reverse_reverse]
        rfl
      rw [congrArg (scoreSum eulerCharge) join] at length
      rw [hp, hs, List.singleton_append]
      conv_lhs => rw [join]
      have count : lengthAt (mark+scoreSum eulerCharge (q::parts.mid++pivot::tail)-cap)
          q (parts.mid.append (pivot::tail)) = (tail.reverse++[pivot]).length := length
      change q :: ((parts.mid++pivot::tail).reverse.take
        (lengthAt _ q (parts.mid.append (pivot::tail)))).reverse = q :: pivot :: tail
      rw [count, taken]

/-- Above the mark threshold all the ordinary primes form the short axis.
Below it, the deterministic head and suffix are used. -/
def selector (X b : ℝ) : RowSelector := fun p d =>
  if b*log X < log (p:ℝ) then d
  else (rowWord (log (p:ℝ)) (b*log X) (primeWord d)).toFinset

theorem selector_subset (X b : ℝ) (p : ℕ) (d : Finset ℕ) : selector X b p d ⊆ d := by
  unfold selector
  split
  · exact Subset.rfl
  · intro q hq
    rw [←primeWord_toFinset d,List.mem_toFinset]
    exact (row_sublist ..).subset (List.mem_toFinset.mp hq)

/-- The selection changes the axes while conserving the signed remainder
of precisely the same sieve weights. -/
theorem remainder_at_eq_physical (n A B baseCap : ℕ) (markCap : ℕ → ℕ)
    (terminal : ℕ → ℤ) (b : ℝ) (large : 3 ≤ cutoff n) :
    let X := reference n
    let choose := selector X b
    let key := ScoreSieveWordMasks.actualKey terminal
    remainderAt n A B baseCap markCap terminal =
      ∑ c ∈ physicalSupport (supportAt X terminal baseCap markCap choose key),
        weightAt X choose key (decode (ordinarySet X) c) *
          ScoreSieveOddTent.discrepancy (B - A) A (c.1 * c.2) := by
  exact ScoreSieveShiftedAssembly.remainder_at_eq_physical n A B baseCap markCap terminal _ _ large
    (fun p _ d _ => selector_subset _ _ p d)

#print axioms row_of_route
#print axioms selector_subset
#print axioms remainder_at_eq_physical

end
end OppermannP2.HeadTailSelection
