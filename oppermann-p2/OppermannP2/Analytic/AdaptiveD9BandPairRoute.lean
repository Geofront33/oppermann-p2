import OppermannP2.Analytic.AdaptiveD9VariablePairSpatial

/-! Fixed choices among the priced pair orientations. A fixed choice is
always at least as expensive as taking the available minimum. -/

namespace OppermannP2.AdaptivePairSpatialWord

open BrunBudget AdaptivePairD6Words

set_option Elab.async false

inductive TailChoice where
  | separate (lowLeft highLeft : Bool)
  | bothLeft
  | bothRight

structure PairChoice where
  prefixLeft : Bool
  tail : ℕ → TailChoice

private def selectAxis (left : Bool) (l r : Option ℕ) : Option ℕ := if left then l else r

def prefixWith (a p t rho tau : ℕ) (left : Bool) : Option ℕ :=
  if left then (rectangleAt a true p t rho tau).map (fun w => scaleWord w 867 1000)
  else rectangleAt a false t p tau rho

def twoBitsWith (a p t rho tau : ℕ) (route : TailChoice) : Option ℕ :=
  let half := ceilDiv tau 2
  let loL := rectangleAt a true p t rho tau
  let hiL := rectangleAt a true p (t+1) rho half
  let loR := rectangleAt a false t p tau rho
  let hiR := rectangleAt a false (t+1) p half rho
  match route with
  | .separate left right => do
      let lo ← selectAxis left loL loR
      let hi ← selectAxis right hiL hiR
      some (lo+hi)
  | .bothLeft => do
      let lo ← loL
      let hi ← hiL
      some (scaleWord (lo+hi) (72*867) 100000)
  | .bothRight => do
      let lo ← loR
      let hi ← hiR
      some (scaleWord (lo+hi) 72 100)

private theorem smaller_left {x y : Option ℕ} {w : ℕ} (chosen : x=some w) :
    ∃ v, smaller x y=some v ∧ v≤w := by
  subst x
  cases y
  · exact ⟨w,rfl,le_rfl⟩
  · exact ⟨_,rfl,min_le_left ..⟩

private theorem smaller_right {x y : Option ℕ} {w : ℕ} (chosen : y=some w) :
    ∃ v, smaller x y=some v ∧ v≤w := by
  subst y
  cases x
  · exact ⟨w,rfl,le_rfl⟩
  · exact ⟨_,rfl,min_le_right ..⟩

private theorem smaller_chosen {x y : Option ℕ} {w : ℕ} (left : Bool)
    (chosen : (if left then x else y)=some w) : ∃ v, smaller x y=some v ∧ v≤w := by
  cases left
  · exact smaller_right (by simpa using chosen)
  · exact smaller_left (by simpa using chosen)

theorem prefixWith_bound {a p t rho tau w : ℕ} (choice : Bool)
    (chosen : prefixWith a p t rho tau choice=some w) :
    ∃ v, prefixPriceAt a p t rho tau=some v ∧ v≤w := by
  exact smaller_chosen choice chosen

private theorem twoBitsWith_bound_aux (loL hiL loR hiR : Option ℕ) (route : TailChoice) {w : ℕ}
    (chosen : (match route with
      | .separate pl ph => do
          let lo ← selectAxis pl loL loR
          let hi ← selectAxis ph hiL hiR
          some (lo+hi)
      | .bothLeft => do
          let lo ← loL
          let hi ← hiL
          some (scaleWord (lo+hi) (72*867) 100000)
      | .bothRight => do
          let lo ← loR
          let hi ← hiR
          some (scaleWord (lo+hi) 72 100))=some w) :
    ∃ v, (do
      let lo ← smaller loL loR
      let hi ← smaller hiL hiR
      let bothL := do
        let lo ← loL
        let hi ← hiL
        some (scaleWord (lo+hi) (72*867) 100000)
      let bothR := do
        let lo ← loR
        let hi ← hiR
        some (scaleWord (lo+hi) 72 100)
      smaller (some (lo+hi)) (smaller bothL bothR))=some v ∧ v≤w := by
  let leftPrice := do
    let lo ← loL
    let hi ← hiL
    some (scaleWord (lo+hi) (72*867) 100000)
  let rightPrice := do
    let lo ← loR
    let hi ← hiR
    some (scaleWord (lo+hi) 72 100)
  cases route with
  | separate pl ph =>
    obtain ⟨l,ll,remaining⟩ := Option.bind_eq_some_iff.mp chosen
    obtain ⟨h,hh,paid⟩ := Option.bind_eq_some_iff.mp remaining
    obtain ⟨l',pickL,lower⟩ := smaller_chosen pl ll
    obtain ⟨h',pickH,higher⟩ := smaller_chosen ph hh
    simp only [pickL,pickH]
    obtain ⟨v,actual,bound⟩ := smaller_left (x:=some (l'+h')) (y:=smaller leftPrice rightPrice) rfl
    exact ⟨v,actual,bound.trans ((Nat.add_le_add lower higher).trans_eq (Option.some.inj paid))⟩
  | bothLeft =>
    obtain ⟨l,ll,rest⟩ := Option.bind_eq_some_iff.mp chosen
    obtain ⟨h,hh,_⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨l',pickL,_⟩ := smaller_left (y:=loR) ll
    obtain ⟨h',pickH,_⟩ := smaller_left (y:=hiR) hh
    simp only [pickL,pickH]
    obtain ⟨u,best,cut⟩ := smaller_left (y:=rightPrice) chosen
    obtain ⟨v,actual,bound⟩ := smaller_right (x:=some (l'+h')) best
    exact ⟨v,actual,bound.trans cut⟩
  | bothRight =>
    obtain ⟨l,ll,rest⟩ := Option.bind_eq_some_iff.mp chosen
    obtain ⟨h,hh,_⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨l',pickL,_⟩ := smaller_right (x:=loL) ll
    obtain ⟨h',pickH,_⟩ := smaller_right (x:=hiL) hh
    simp only [pickL,pickH]
    obtain ⟨u,best,cut⟩ := smaller_right (x:=leftPrice) chosen
    obtain ⟨v,actual,bound⟩ := smaller_right (x:=some (l'+h')) best
    exact ⟨v,actual,bound.trans cut⟩

theorem twoBitsWith_bound {a p t rho tau w : ℕ} (route : TailChoice)
    (chosen : twoBitsWith a p t rho tau route=some w) :
    ∃ v, twoBitsAt a p t rho tau=some v ∧ v≤w :=
  twoBitsWith_bound_aux _ _ _ _ route chosen

def tailWith (a p q level : ℕ) (support : ℕ→ℕ) (route : ℕ→TailChoice) : List ℕ → Option ℕ
  | [] => some 0
  | k::ks => do
      let rest ← tailWith a p q level support route ks
      let density := support k
      if density=0 then some rest else
        let price ← twoBitsWith a p (q+level/4-k) (primeWord p) (productWord (primeWord q) density) (route k)
        some (price+rest)

theorem tailWith_bound {a p q level w : ℕ} {support : ℕ→ℕ} (route : ℕ→TailChoice) (cells : List ℕ)
    (chosen : tailWith a p q level support route cells=some w) :
    ∃ v, tailCostAt a p q level support cells=some v ∧ v≤w := by
  induction cells generalizing w with
  | nil => exact ⟨0,rfl,(Option.some.inj chosen).le⟩
  | cons k ks ih =>
    unfold tailWith at chosen
    obtain ⟨rest,finish,join⟩ := Option.bind_eq_some_iff.mp chosen
    obtain ⟨prior,done,lower⟩ := ih finish
    unfold tailCostAt
    simp only [done]
    by_cases skip : support k=0
    · simp only [skip,ite_true] at join ⊢
      exact ⟨prior,rfl,lower.trans_eq (Option.some.inj join)⟩
    · simp only [skip,ite_false] at join ⊢
      obtain ⟨word,amount,paid⟩ := Option.bind_eq_some_iff.mp join
      obtain ⟨better,actual,bound⟩ := twoBitsWith_bound (route k) amount
      exact ⟨better+prior,by rw [actual]; rfl,
        (Nat.add_le_add bound lower).trans_eq (Option.some.inj paid)⟩

private theorem scaleWord_mono {n m : ℕ} (h : n ≤ m) (c d : ℕ) : scaleWord n c d ≤ scaleWord m c d := by
  unfold scaleWord ceilDiv
  exact Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right (Nat.mul_le_mul_right c h) d) 1)

def spatialWith (Z a p q level : ℕ) (support : ℕ→ℕ) (route : PairChoice) : Option ℕ := do
  let first ← prefixWith a p (q+level/4-15) (primeWord p) (primeWord q) route.prefixLeft
  let tail ← tailWith a p q level support route.tail (List.Ico 1 16)
  some (productWord (fractionWord (62*Z) 100) (scaleWord first 7 2+tail))

theorem spatialWith_bound {Z a p q level w : ℕ} {support : ℕ→ℕ} (route : PairChoice)
    (chosen : spatialWith Z a p q level support route=some w) :
    ∃ v, AdaptiveD9VariablePairSpatial.spatialAt Z a p q level support=some v ∧ v≤w := by
  unfold spatialWith at chosen
  obtain ⟨first,sel,rest⟩ := Option.bind_eq_some_iff.mp chosen
  obtain ⟨tail,part,paid⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨left,actualL,boundL⟩ := prefixWith_bound route.prefixLeft sel
  obtain ⟨right,actualR,boundR⟩ := tailWith_bound route.tail (List.Ico 1 16) part
  unfold AdaptiveD9VariablePairSpatial.spatialAt
  rw [actualL,actualR]
  refine ⟨_,rfl,?_⟩
  apply Nat.le_trans _ (Option.some.inj paid).le
  have le := Nat.add_le_add (scaleWord_mono boundL 7 2) boundR
  unfold productWord ceilDiv
  exact Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ le) _) _)

#print axioms spatialWith_bound

end OppermannP2.AdaptivePairSpatialWord
