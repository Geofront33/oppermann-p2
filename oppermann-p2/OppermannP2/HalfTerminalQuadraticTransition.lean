import OppermannP2.HalfTerminalQuadraticMarkedStep

/-! The hard and four marked channels of one terminal transition. -/

namespace OppermannP2.HalfTerminalQuadratic

open Finset LegendreP2.FiniteSieve HalfJoint
open LegendreP2.Greaves (GroupCertificate)
open LegendreP2.Joint (hits)
open SieveMass (halfInterval)
open private fold_min_bound from OppermannP2.HalfTerminalQuadraticWords

def stageDegree (g : Group) (s : ℕ) : ℕ := min 5 (min g.size ((terminalHigh-s)/g.score))

def truncationAvailable (g : Group) (s m j : ℕ) (up : Bool) : Prop :=
  j ≤ stageDegree g s ∧ legal up j g.size ∧
    (j < g.size → channelResidual s m < ((j+1:ℕ):ℤ)*(g.score-944:ℕ) → j+1 ≤ stageDegree g s)

instance (g : Group) (s m j : ℕ) (up : Bool) : Decidable (truncationAvailable g s m j up) := by
  unfold truncationAvailable
  infer_instance

def truncationOffers (old : TerminalWords) (base : Table) (initial up : Bool)
    (Q previousWeight s m : ℕ) (g : Group) : List ℤ :=
  ((List.range (stageDegree g s+1)).filter (fun j => decide (truncationAvailable g s m j up))).map
    (fun j => old.truncated base initial up Q previousWeight s m j g (old.correction Q s m j g))

def occupancyOffers (old : TerminalWords) (initial up : Bool) (Q level s m M : ℕ) (g : Group) : List ℤ :=
  let b := g.score-944
  let a := (channelResidual s m).toNat
  if up=true ∧ (b:ℤ) ≤ channelResidual s m then
    (if s+g.score ≤ terminalHigh then [old.occupied initial Q level s m a b M g] else []) ++
      (if 2 ≤ stageDegree g s then
        [old.quadratic initial Q 2 level s m a b M g, old.quadratic initial Q 3 level s m a b M g]
       else [])
  else []

def localMark (old : TerminalWords) (base nextHard : Table) (initial up : Bool)
    (Q level previousWeight s m M : ℕ) (g : Group) : ℤ :=
  let offers := truncationOffers old base initial up Q previousWeight s m g ++
    occupancyOffers old initial up Q level s m M g
  offers.foldl min (fallbackAt base nextHard s m (g.score-944) up)

def nextMark (offersAt : ℕ→ℕ→Bool→ℤ) (hard : Table) : ℕ→ℕ→Bool→ℤ
  | 0,s,up => offersAt 0 s up
  | m+1,s,up => min (offersAt (m+1) s up) (neighborAt hard s (nextMark offersAt hard m s up) up)

def TerminalWords.advance (old : TerminalWords) (base : Table) (initial : Bool)
    (Q level previousWeight M : ℕ) (g : Group) : TerminalWords :=
  let hard := terminalHardAfter Q M g old.hard
  ⟨hard,nextMark (fun m s up => localMark old base hard initial up Q level previousWeight s m M g) hard⟩

private theorem depth_fits {g : Group} {s j : ℕ} (pos : 0 < g.score) (live : s ≤ terminalHigh)
    (depth : j ≤ stageDegree g s) : s+j*g.score ≤ terminalHigh := by
  have limited := depth.trans ((min_le_right 5 _).trans (min_le_right g.size _))
  have mul := (Nat.le_div_iff_mul_le pos).mp limited
  omega

set_option maxRecDepth 60000 in
theorem TerminalWords.advance_sound {Q n A lower level previousWeight M : ℕ}
    {initial : Bool} {base P B : Finset ℕ} {w : ℕ→ℝ} {g : Group}
    {old : TerminalWords} (prior : old.Sound Q n A lower level initial base P w)
    (cert : GroupCertificate Q terminalHigh B g 1) (hQ : 0 < Q) (positive : 0 < M)
    (disjoint : Disjoint (base∪P) B) (primes : ∀ p∈base∪P,p.Prime)
    (prev : level ≤ g.score) (hasStart : initial=true ∨ 0 < level)
    (large : 944 ≤ g.score)
    (complete : g.size*g.score ≤ terminalHigh → B.card=g.size)
    (weights : ∀ p∈P,0 ≤ w p ∧ w p ≤ previousWeight) (previous_le : previousWeight ≤ g.score-944)
    (mark : ∀ p∈B,w p=(g.score-944:ℕ))
    (count : ∀ x∈halfInterval n A,(hits B x).card ≤ M)
    (baseWords : Table) (baseBound : ∀ {e t},TerminalCell lower base e t →
      hardMass Q n A e base ≤ baseWords.pos t) :
    (old.advance baseWords initial Q level previousWeight M g).Sound Q n A lower
      g.score false base (P∪B) w := by
  have hard {d s : ℕ} (cell : TerminalCell lower (base∪(P∪B)) d s) :
      hardMass Q n A d (base∪(P∪B)) ≤ (terminalHardAfter Q M g old.hard).pos s ∧
      -hardMass Q n A d (base∪(P∪B)) ≤ (terminalHardAfter Q M g old.hard).neg s := by
    rw [←union_assoc] at cell ⊢
    exact terminalHardAfter_sound hQ positive cert disjoint primes cell
      (fun x hx _ => count x hx) old.hard (fun c => prior.hard c)
  constructor
  · exact fun c => hard c
  · intro d s m cell channel live up
    have active := live.resolve_left (by decide : ¬ false = true)
    let hardWords := terminalHardAfter Q M g old.hard
    have newHard := hard cell
    have joined : TerminalCell lower ((base∪P)∪B) d s := by simpa only [union_assoc] using cell
    let value (i : ℕ) := signed Q n A d (jointWeight n A base (P∪B) w (channelResidual s i)) up
    have cap : ∀ p∈P,0 ≤ w p ∧ w p ≤ ((g.score-944:ℕ):ℝ) := fun p hp =>
      ⟨(weights p hp).1,(weights p hp).2.trans (Nat.cast_le.mpr previous_le)⟩
    have newCap : ∀ p∈P∪B,0 ≤ w p ∧ w p ≤ ((g.score-944:ℕ):ℝ) := by
      intro p hp
      rcases mem_union.mp hp with old | fresh
      · exact cap p old
      · rw [mark p fresh]
        exact ⟨Nat.cast_nonneg _,le_rfl⟩
    have localProof (i : ℕ) (channel : i < 4) (live : (i+1)*g.score ≤ s) :
        value i ≤ localMark old baseWords hardWords initial up Q level previousWeight s i M g := by
      unfold localMark
      apply fold_min_bound
      · exact fallbackAt_sound w baseWords hardWords newCap (baseBound joined.previous.previous)
          newHard.1 newHard.2
      · intro word stored
        rcases List.mem_append.mp stored with ordinary | occupied
        · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ordinary
          have allowed := of_decide_eq_true (List.mem_filter.mp hj).2
          obtain ⟨depth,legalSize,hasRoom⟩ := allowed
          have fits := depth_fits cert.score_pos cell.live depth
          have room : j*g.score ≤ terminalHigh := (Nat.le_add_left _ _).trans fits
          have legalActual : legal up j B.card := legalSize.imp_right (fun eq =>
            eq.trans (complete (eq ▸ room)).symm)
          have correction := TerminalWords.correction_sound prior cert hQ cell.starts room (fun size excess =>
            depth_fits cert.score_pos cell.live (hasRoom size (by linarith only [excess])))
          exact TerminalWords.truncated_sound prior cert hQ disjoint primes prev live large fits room joined
            weights mark legalActual baseWords baseBound _ correction.1 correction.2
        · by_cases available : up=true ∧ ((g.score-944:ℕ):ℤ) ≤ channelResidual s i
          · rw [occupancyOffers,ite_eq_left available] at occupied
            obtain ⟨rfl,order⟩ := available
            let a := (channelResidual s i).toNat
            let b := g.score-944
            have anchor : (a:ℤ)=channelResidual s i := Int.toNat_of_nonneg ((Int.natCast_nonneg b).trans order)
            have ordered : b ≤ a := by omega
            rcases List.mem_append.mp occupied with one | two
            · by_cases fits : s+g.score ≤ terminalHigh
              · rw [ite_eq_left fits] at one
                obtain rfl := List.mem_singleton.mp one
                exact TerminalWords.occupied_sound prior cert hQ positive disjoint primes prev hasStart channel live fits
                  joined (Nat.cast_nonneg _) (weightCap:=previousWeight) weights mark
                  (fun x hx _ => count x hx) anchor ordered ((Nat.le_add_left _ _).trans fits)
              · simp [fits] at one
            · by_cases allowed : 2 ≤ stageDegree g s
              · rw [ite_eq_left allowed] at two
                have fits := depth_fits cert.score_pos cell.live allowed
                have room : 2*g.score ≤ terminalHigh := (Nat.le_add_left _ _).trans fits
                simp only [List.mem_cons,List.not_mem_nil,or_false] at two
                rcases two with rfl|rfl
                · exact TerminalWords.quadratic_sound prior cert hQ (by decide : 0 < 2) disjoint primes prev hasStart
                    channel live fits joined (Nat.cast_nonneg _) (weightCap:=previousWeight) weights mark
                    (fun x hx _ => count x hx) anchor ordered room
                · exact TerminalWords.quadratic_sound prior cert hQ (by decide : 0 < 3) disjoint primes prev hasStart
                    channel live fits joined (Nat.cast_nonneg _) (weightCap:=previousWeight) weights mark
                    (fun x hx _ => count x hx) anchor ordered room
              · simp [allowed] at two
          · simp [occupancyOffers,available] at occupied
    change value m ≤ nextMark
      (fun i t sign => localMark old baseWords hardWords initial sign Q level previousWeight t i M g) hardWords m s up
    induction m with
    | zero => exact localProof 0 channel active
    | succ i ih =>
      rw [nextMark.eq_2,Int.cast_min]
      have previousActive := (Nat.mul_le_mul_right g.score (Nat.le_succ (i+1))).trans active
      exact le_min (localProof (i+1) channel active)
        (neighborAt_sound w hardWords _ (ih (by omega) (Or.inr previousActive) previousActive)
          newHard.1 newHard.2)

#print axioms TerminalWords.advance_sound

end OppermannP2.HalfTerminalQuadratic
