import OppermannP2.HalfTerminalQuadraticPackedOffer
import OppermannP2.HalfTerminalQuadraticTransition

/-! The common stage recurrence before compiling its even-address columns. -/

namespace OppermannP2.HalfTerminalQuadratic

open Finset LegendreP2.FiniteSieve HalfJoint
open LegendreP2.Greaves (GroupCertificate)
open LegendreP2.Joint (hits linear)
open LegendreP2.Joint.Direct25 (term)
open SieveMass (halfInterval)
open private fold_min_bound from OppermannP2.HalfTerminalQuadraticWords
open private depth_fits from OppermannP2.HalfTerminalQuadraticTransition

set_option Elab.async false
set_option maxRecDepth 8192

def TerminalWords.compactChild (old : TerminalWords) (base : Table) (initial : Bool)
    (previousWeight s m : ℕ) (up : Bool) : ℤ :=
  if m < 4 then old.marks m s up else
    let target := channelResidual s m
    let drift := target-channelResidual s 3
    let moved := old.marks 3 s up+linear (if up then drift else -drift) (old.hard.pos s) (old.hard.neg s)
    if up=true ∧ initial=false then
      min moved ((previousWeight:ℤ)*base.pos s+
        linear (target-previousWeight) (old.hard.pos s) (old.hard.neg s))
    else moved

private theorem child_le_compactChild (old : TerminalWords) (base : Table) (initial up : Bool)
    (previousWeight s m : ℕ) :
    old.childAt base initial previousWeight s m up ≤ old.compactChild base initial previousWeight s m up := by
  unfold TerminalWords.childAt TerminalWords.compactChild
  by_cases small : m < 4
  · simp [small]
  simp only [ite_eq_right small]
  by_cases extrap : up=true ∧ initial=false
  · simp only [ite_eq_left extrap]
    split
    next h =>
      apply (min_le_left _ _).trans
      split <;> first | exact min_le_left _ _ | exact le_rfl
    next h =>
      split <;> first | exact min_le_left _ _ | exact le_rfl
  · simp [extrap]

private theorem addterm_mono (Q : ℕ) (hQ : 0 < Q) (g : Group) (j : ℕ) {x y : ℤ} (h : x≤y) :
    addterm Q g x j ≤ addterm Q g y j := by
  unfold addterm ceilZ
  apply neg_le_neg
  apply Int.ediv_le_ediv (by exact_mod_cast hQ)
  apply neg_le_neg
  by_cases xp : 0≤x
  · simp only [ite_eq_left xp,ite_eq_left (xp.trans h)]
    exact mul_le_mul_of_nonneg_right h (Int.natCast_nonneg _)
  · simp only [ite_eq_right xp]
    by_cases yp : 0≤y
    · rw [ite_eq_left yp]
      exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge xp) (Int.natCast_nonneg _)).trans
        (mul_nonneg yp (Int.natCast_nonneg _))
    · rw [ite_eq_right yp]
      exact mul_le_mul_of_nonneg_right h (Int.natCast_nonneg _)

def TerminalWords.compactTruncated (old : TerminalWords) (base : Table) (initial up : Bool)
    (Q previousWeight s m j : ℕ) (g : Group) : ℤ :=
  (∑ k ∈ range (j+1), term Q g (fun i => old.compactChild base initial previousWeight
    (s+i*g.score) (m+i) (flip up i)) k)+old.correction Q s m j g

private theorem truncated_le_compactTruncated (old : TerminalWords) (base : Table) (initial up : Bool)
    {Q : ℕ} (hQ : 0 < Q) (previousWeight s m j : ℕ) (g : Group) :
    old.truncated base initial up Q previousWeight s m j g (old.correction Q s m j g) ≤
      old.compactTruncated base initial up Q previousWeight s m j g := by
  unfold TerminalWords.truncated TerminalWords.compactTruncated
  refine add_le_add ?_ le_rfl
  apply sum_le_sum
  intro k _
  unfold term
  split
  · exact child_le_compactChild _ _ _ _ _ _ _
  · exact addterm_mono Q hQ g k (child_le_compactChild _ _ _ _ _ _ _)

def TerminalWords.compactOffers (old : TerminalWords) (base updated : Table) (initial up : Bool)
    (Q level previousWeight s m : ℕ) (g : Group) : ℤ :=
  let ordinary := (List.range 6).filterMap fun j =>
    if truncationAvailable g s m j up then some (old.compactTruncated base initial up Q previousWeight s m j g)
    else none
  let quadratic := if up=true ∧ 2 ≤ stageDegree g s then
    [old.packedQuadratic initial Q 2 level s m (channelResidual s m).toNat (g.score-944) g,
      old.packedQuadratic initial Q 3 level s m (channelResidual s m).toNat (g.score-944) g]
    else []
  (ordinary ++ quadratic).foldl min (fallbackAt base updated s m (g.score-944) up)

def TerminalWords.compactAdvance (old : TerminalWords) (base : Table) (initial : Bool)
    (Q level previousWeight : ℕ) (g : Group) : TerminalWords :=
  let updated := step Q terminalHigh g old.hard
  ⟨updated,nextMark (fun m s up => old.compactOffers base updated initial up Q level previousWeight s m g) updated⟩

theorem TerminalWords.compactAdvance_sound {Q n A lower level previousWeight : ℕ}
    {initial : Bool} {base P B : Finset ℕ} {w : ℕ → ℝ} {g : Group}
    {old : TerminalWords} (prior : old.Sound Q n A lower level initial base P w)
    (cert : GroupCertificate Q terminalHigh B g 1) (hQ : 0 < Q)
    (disjoint : Disjoint (base∪P) B) (primes : ∀ p∈base∪P,p.Prime)
    (prev : level ≤ g.score) (rebate : 944 ≤ g.score)
    (complete : g.size*g.score ≤ terminalHigh → B.card=g.size)
    (weights : ∀ p∈P,0 ≤ w p ∧ w p ≤ previousWeight) (previous_le : previousWeight ≤ g.score-944)
    (mark : ∀ p∈B,w p=(g.score-944:ℕ))
    (baseWords : Table) (baseBound : ∀ {e t},TerminalCell lower base e t →
      hardMass Q n A e base ≤ baseWords.pos t) :
    (old.compactAdvance baseWords initial Q level previousWeight g).Sound Q n A lower
      g.score false base (P∪B) w := by
  let updated := step Q terminalHigh g old.hard
  have hard {d s : ℕ} (cell : TerminalCell lower (base∪(P∪B)) d s) :
      hardMass Q n A d (base∪(P∪B)) ≤ updated.pos s ∧
      -hardMass Q n A d (base∪(P∪B)) ≤ updated.neg s := by
    rw [←union_assoc] at cell ⊢
    exact terminal_hard_step_sound hQ cert disjoint primes cell old.hard (fun c => prior.hard c)
  constructor
  · exact fun c => hard c
  · intro d s m cell channel live up
    have active := live.resolve_left (by decide : ¬false=true)
    have bound := hard cell
    have joined : TerminalCell lower ((base∪P)∪B) d s := by simpa only [union_assoc] using cell
    let value (i : ℕ) := signed Q n A d (jointWeight n A base (P∪B) w (channelResidual s i)) up
    have capped : ∀ p∈P∪B,0 ≤ w p ∧ w p ≤ ((g.score-944:ℕ):ℝ) := by
      intro p hp
      rcases mem_union.mp hp with old | fresh
      · exact ⟨(weights p old).1,(weights p old).2.trans (Nat.cast_le.mpr previous_le)⟩
      · rw [mark p fresh]
        exact ⟨Nat.cast_nonneg _,le_rfl⟩
    have localProof (i : ℕ) (channel : i < 4) (live : (i+1)*g.score ≤ s) :
        value i ≤ old.compactOffers baseWords updated initial up Q level previousWeight s i g := by
      unfold TerminalWords.compactOffers
      apply fold_min_bound
      · exact fallbackAt_sound w baseWords updated capped (baseBound joined.previous.previous) bound.1 bound.2
      · intro word stored
        rcases List.mem_append.mp stored with ordinary | quadratic
        · obtain ⟨j,_,candidate⟩ := List.mem_filterMap.mp ordinary
          split at candidate
          next allowed =>
            obtain rfl := Option.some.inj candidate
            obtain ⟨depth,legalSize,hasRoom⟩ := allowed
            have fits := depth_fits cert.score_pos cell.live depth
            have room : j*g.score ≤ terminalHigh := (Nat.le_add_left _ _).trans fits
            have legalActual : legal up j B.card := legalSize.imp_right (fun eq =>
              eq.trans (complete (eq ▸ room)).symm)
            have correction := TerminalWords.correction_sound prior cert hQ cell.starts room (fun size excess =>
              depth_fits cert.score_pos cell.live (hasRoom size (by linarith only [excess])))
            exact (TerminalWords.truncated_sound prior cert hQ disjoint primes prev live rebate fits room joined
              weights mark legalActual baseWords baseBound _ correction.1 correction.2).trans
                (Int.cast_le.mpr (truncated_le_compactTruncated old baseWords initial up hQ _ _ _ _ _))
          next => contradiction
        · split at quadratic
          next allowed =>
            obtain ⟨rfl,degree⟩ := allowed
            have fits := depth_fits cert.score_pos cell.live degree
            have room : 2*g.score ≤ terminalHigh := (Nat.le_add_left _ _).trans fits
            have count (x : ℕ) : (hits B x).card ≤ B.card := card_le_card (filter_subset _ _)
            simp only [List.mem_cons,List.not_mem_nil,or_false] at quadratic
            rcases quadratic with rfl | rfl
            · exact TerminalWords.packedQuadratic_sound prior cert hQ (Or.inl rfl) disjoint primes prev rebate
                channel live fits joined (Nat.cast_nonneg _) weights mark (fun x _ _ => count x) room
            · exact TerminalWords.packedQuadratic_sound prior cert hQ (Or.inr rfl) disjoint primes prev rebate
                channel live fits joined (Nat.cast_nonneg _) weights mark (fun x _ _ => count x) room
          next => contradiction
    change value m ≤ nextMark
      (fun i t sign => old.compactOffers baseWords updated initial sign Q level previousWeight t i g) updated m s up
    induction m with
    | zero => exact localProof 0 channel active
    | succ i ih =>
      rw [nextMark.eq_2,Int.cast_min]
      have early := (Nat.mul_le_mul_right g.score (Nat.le_succ (i+1))).trans active
      exact le_min (localProof (i+1) channel active)
        (neighborAt_sound w updated _ (ih (by omega) (Or.inr early) early) bound.1 bound.2)

#print axioms TerminalWords.compactAdvance_sound

end OppermannP2.HalfTerminalQuadratic
