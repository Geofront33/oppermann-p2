import OppermannP2.HalfTerminalQuadraticRebate
import OppermannP2.HalfTerminalQuadraticTransition
import OppermannP2.HalfTerminalQuadraticRebate800Schedule

/-! Directed terminal transitions at a variable rebate. The hard transition and the
weighted layer inequalities are shared with the fixed-trim replay. -/

namespace OppermannP2.HalfTerminalQuadratic.Rebate

open Finset LegendreP2 LegendreP2.FiniteSieve HalfJoint
open LegendreP2.Greaves (GroupCertificate)
open LegendreP2.Joint (linear hits)
open LegendreP2.Joint.Direct25 (term)
open LegendreP2.BlockSieve (divisor)
open HalfGreaves.Recurrence (hardWeight_nonneg multiples)
open SieveMass (halfInterval)
open private fold_min_bound from OppermannP2.HalfTerminalQuadraticWords
open private HalfJoint.addterm_nonneg from OppermannP2.HalfJointClamped
open private depth_fits from OppermannP2.HalfTerminalQuadraticTransition

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0

private theorem residual_next (trim s m : ℕ) :
    residual trim s (m+1)=residual trim s m+2*(trim:ℤ) := by
  unfold residual
  push_cast
  ring

private def translatedOffer (trim : ℕ) (hard : Table) (marked : ℕ→ℕ→Bool→ℤ)
    (s m target : ℕ) (upper : Bool) : ℤ :=
  let drift := (target:ℤ)-residual trim s m
  marked m s upper+linear (if upper then drift else -drift) (hard.pos s) (hard.neg s)

private def channelOffers (trim : ℕ) (hard : Table) (marked : ℕ→ℕ→Bool→ℤ)
    (s last target : ℕ) (upper : Bool) (m : ℕ) : List ℤ :=
  let a := residual trim s m
  let b := residual trim s (m+1)
  let moved := translatedOffer trim hard marked s m target upper
  if m<last ∧ a≤target ∧ (target:ℤ)≤b then
    [moved,interpolatedWord a b target (marked m s upper) (marked (m+1) s upper)]
  else [moved]

/-- The lowest of the translated, interpolated, and zero-hit offers at a given address. -/
def signedWordAt (trim : ℕ) (hard : Table) (marked : ℕ→ℕ→Bool→ℤ)
    (s last target : ℕ) (upper : Bool) : ℤ :=
  let start := if upper then translatedOffer trim hard marked s 0 target upper else
    min 0 (linear (-(target:ℤ)) (hard.pos s) (hard.neg s))
  ((List.range (last+1)).flatMap (channelOffers trim hard marked s last target upper)).foldl min start

theorem signedWordAt_sound {trim Q n A d s last : ℕ} {base P : Finset ℕ} {cap : ℝ}
    (trimPos : 0 < trim) (w : ℕ→ℝ) (target : ℕ) (upper : Bool) (hard : Table) (marked : ℕ→ℕ→Bool→ℤ)
    (cap_nonnegative : 0≤cap) (weights : ∀ p∈P,0≤w p ∧ w p≤cap)
    (positive : hardMass Q n A d (base∪P) ≤ hard.pos s)
    (negative : -hardMass Q n A d (base∪P) ≤ hard.neg s)
    (stored : ∀ m≤last,signed Q n A d (jointWeight n A base P w (residual trim s m)) upper ≤
      marked m s upper) :
    signed Q n A d (jointWeight n A base P w target) upper ≤ signedWordAt trim hard marked s last target upper := by
  have translate (m : ℕ) (fit : m≤last) :
      signed Q n A d (jointWeight n A base P w target) upper ≤
        (translatedOffer trim hard marked s m target upper:ℤ) := by
    simpa only [translatedOffer,Int.cast_natCast] using
      signed_at_translated_word (target:=(target:ℤ)) w upper (stored m fit) positive negative
  unfold signedWordAt
  apply fold_min_bound
  · cases upper
    · simpa only [Bool.false_eq_true,ite_false] using
        signed_at_negative_fallback w target cap_nonnegative weights positive negative
    · simpa only [ite_true] using translate 0 (Nat.zero_le _)
  · intro word occurs
    obtain ⟨m,h,found⟩ := List.mem_flatMap.mp occurs
    have range : m≤last := Nat.lt_succ_iff.mp (List.mem_range.mp h)
    simp only [channelOffers] at found
    split at found
    next enclosed =>
      simp only [List.mem_cons,List.not_mem_nil,or_false] at found
      rcases found with eq|eq
      · rw [eq]
        exact translate m range
      · rw [eq]
        have increased : residual trim s m < residual trim s (m+1) := by
          rw [residual_next]
          exact lt_add_of_pos_right _ (by positivity)
        simpa only [Int.cast_natCast] using signed_between_words w upper increased
          enclosed.2.1 enclosed.2.2 (stored m range) (stored (m+1) (by omega))
    next =>
      rw [List.mem_singleton.mp found]
      exact translate m range

def readAt (trim : ℕ) (t : TerminalWords) (initial : Bool) (level s target : ℕ) (up : Bool) : ℤ :=
  signedWordAt trim t.hard t.marks s (TerminalWords.lastChannel initial level s) target up

theorem readAt_sound {trim Q n A lower level d s target : ℕ} {initial up : Bool}
    {base P : Finset ℕ} {w : ℕ→ℝ} {t : TerminalWords} {cap : ℝ}
    (trimPos : 0 < trim) (sound : Sound trim Q n A lower level initial base P w t)
    (reachable : initial=true ∨ 0<level ∧ level ≤ s)
    (cell : TerminalCell lower (base∪P) d s) (cap_nonnegative : 0 ≤ cap)
    (weights : ∀ p∈P,0 ≤ w p ∧ w p ≤ cap) :
    signed Q n A d (jointWeight n A base P w target) up ≤ readAt trim t initial level s target up := by
  obtain ⟨positive,negative⟩ := sound.hard cell
  apply signedWordAt_sound trimPos w target up t.hard t.marks cap_nonnegative weights positive negative
  intro m available
  have small : TerminalWords.lastChannel initial level s ≤ 3 := by
    unfold TerminalWords.lastChannel
    split <;> first | exact le_rfl | exact min_le_left _ _
  apply sound.marked cell (by omega) _ up
  rcases reachable with first | ⟨levelPositive, levelFits⟩
  · exact Or.inl first
  by_cases first : initial=true
  · exact Or.inl first
  apply Or.inr
  have quotientPositive : 1 ≤ s/level :=
    (Nat.le_div_iff_mul_le levelPositive).mpr (by simpa only [Nat.one_mul] using levelFits)
  apply (Nat.le_div_iff_mul_le levelPositive).mp
  rw [TerminalWords.lastChannel,ite_eq_right first] at available
  have atMost := available.trans (min_le_right 3 (s/level-1))
  omega

def childAt (trim : ℕ) (t : TerminalWords) (baseWords : Table)
    (initial : Bool) (previousWeight s m : ℕ) (up : Bool) : ℤ :=
  if m<4 then t.marks m s up else
    let a := residual trim s 3
    let target := residual trim s m
    let drift := target-a
    let moved := t.marks 3 s up+linear (if up then drift else -drift) (t.hard.pos s) (t.hard.neg s)
    if up=true ∧ initial=false then
      let full := (previousWeight:ℤ)*baseWords.pos s
      let atFull := full+linear (target-previousWeight) (t.hard.pos s) (t.hard.neg s)
      let first := min moved atFull
      let scaled := if 0<a then min first (ceilZ (target*t.marks 3 s true) a.toNat) else first
      if a<target ∧ target<previousWeight then
        min scaled (interpolatedWord a previousWeight target (t.marks 3 s true) full)
      else scaled
    else moved

theorem childAt_sound {trim Q n A d lower level s m previousWeight : ℕ}
    {initial up : Bool} {base P : Finset ℕ} {w : ℕ→ℝ} {t : TerminalWords}
    (prior : Sound trim Q n A lower level initial base P w t)
    (cell : TerminalCell lower (base∪P) d s)
    (reachable : initial=true ∨ (m+1)*level ≤ s)
    (weights : ∀ p∈P,0≤w p ∧ w p≤previousWeight) (baseWords : Table)
    (baseBound : hardMass Q n A d base ≤ baseWords.pos s) :
    signed Q n A d (jointWeight n A base P w (residual trim s m)) up ≤
      childAt trim t baseWords initial previousWeight s m up := by
  unfold childAt
  split
  next small => exact prior.marked cell small reachable up
  next high =>
    have early : initial=true ∨ (3+1)*level ≤ s := reachable.imp_right (fun fit =>
      (Nat.mul_le_mul_right level (by omega : 3+1 ≤ m+1)).trans fit)
    have previous := prior.marked cell (m:=3) (by decide) early up
    obtain ⟨positive,negative⟩ := prior.hard cell
    have moved := signed_at_translated_word (target:=residual trim s m) w up previous positive negative
    by_cases extrapolate : up=true ∧ initial=false
    · rw [ite_eq_left extrapolate]
      obtain ⟨rfl,rfl⟩ := extrapolate
      let a := residual trim s 3
      let target := residual trim s m
      let full := (previousWeight:ℤ)*baseWords.pos s
      let F (r : ℤ) := signed Q n A d (jointWeight n A base P w r) true
      let shifted := t.marks 3 s true+linear (target-a) (t.hard.pos s) (t.hard.neg s)
      let fromFull := full+linear (target-previousWeight) (t.hard.pos s) (t.hard.neg s)
      let first := min shifted fromFull
      let scaled := if 0<a then min first (ceilZ (target*t.marks 3 s true) a.toNat) else first
      have last : F previousWeight ≤ full := by
        have wb : ∀ p∈P,0≤w p ∧ w p≤((previousWeight:ℤ):ℝ) := by simpa using weights
        have bound := (marked_fallback_words (a:=(previousWeight:ℤ)) (b:=(previousWeight:ℤ))
          w (by positivity) wb baseBound positive negative).1
        simpa [F,full,sub_self,linear] using bound
      have atFull := signed_at_translated_word (anchor:=(previousWeight:ℤ)) (target:=target)
        w true last positive negative
      have belowFirst : F target ≤ (first:ℝ) := by
        change F target ≤ (min shifted fromFull:ℤ)
        rw [Int.cast_min]
        exact le_min moved atFull
      have atScaled : F target ≤ (scaled:ℝ) := by
        unfold scaled
        split
        next p =>
          rw [Int.cast_min]
          have order : a≤target := by
            have mult := Nat.mul_le_mul_left (2*trim) (show 3 ≤ m by omega)
            unfold a target residual
            have cast : ((2*trim*3:ℕ):ℤ) ≤ ((2*trim*m:ℕ):ℤ) := by exact_mod_cast mult
            push_cast at cast
            exact add_le_add_right cast _
          exact le_min belowFirst (marked_scale_word w p order (fun q hq => (weights q hq).1) previous)
        next => exact belowFirst
      change F target ≤ ((if a<target ∧ target<previousWeight then
        min scaled (interpolatedWord a previousWeight target (t.marks 3 s true) full)
        else scaled):ℤ)
      split
      next between =>
        rw [Int.cast_min]
        exact le_min atScaled (signed_between_words w true
          (between.1.trans between.2) between.1.le between.2.le previous last)
      next => exact atScaled
    · rw [ite_eq_right extrapolate]
      exact moved

def quadratic (trim : ℕ) (old : TerminalWords) (initial : Bool)
    (Q R level s m a b M : ℕ) (g : Group) : ℤ :=
  price Q R g (old.marks m s true)
    (readAt trim old initial level (s+g.score) (firstResidual R a b) false)
    (readAt trim old initial level (s+2*g.score) (secondResidual R a (firstResidual R a b) M) true)

theorem quadratic_sound {trim Q cap R n A lower level d s m a b M : ℕ} {initial : Bool}
    {base P B : Finset ℕ} {w : ℕ→ℝ} {g : Group} {old : TerminalWords} {weightCap : ℝ}
    (trimPos : 0 < trim) (prior : Sound trim Q n A lower level initial base P w old)
    (cert : GroupCertificate Q cap B g 1) (hQ : 0<Q) (rootPos : 0<R)
    (disjoint : Disjoint (base∪P) B) (primes : ∀ p∈base∪P,p.Prime)
    (previous : level ≤ g.score) (hasStart : initial=true ∨ 0<level)
    (channel : m<4) (live : (m+1)*g.score ≤ s) (fits : s+2*g.score ≤ terminalHigh)
    (cell : TerminalCell lower ((base∪P)∪B) d s)
    (cap_nonnegative : 0 ≤ weightCap) (weights : ∀ p∈P,0 ≤ w p ∧ w p ≤ weightCap)
    (blockMark : ∀ p∈B,w p=b) (count : ∀ x∈halfInterval n A, d ∣ x → (hits B x).card ≤ M)
    (anchor : (a:ℤ)=residual trim s m) (ordered : b ≤ a) (room : 2*g.score ≤ cap) :
    signed Q n A d (jointWeight n A base (P∪B) w (residual trim s m)) true ≤ 
      quadratic trim old initial Q R level s m a b M g := by
  rw [←anchor,Int.cast_natCast,quadratic]
  have availability : (m+1)*level ≤ s := (Nat.mul_le_mul_left _ previous).trans live
  have levelFits : level ≤ s := (Nat.le_mul_of_pos_left _ (by omega)).trans availability
  have reach (x : ℕ) : initial=true ∨ 0<level ∧ level ≤ s+x :=
    hasStart.imp_right (fun pos => ⟨pos,levelFits.trans (Nat.le_add_right ..)⟩)
  apply marked_word_sound hQ rootPos ordered room cert (disjoint.mono_left subset_union_right)
    w (fun p hp => (weights p hp).1) blockMark (fun p hp => cell.coprime p (mem_union_right _ hp)) count
  · have stored := prior.marked cell.previous channel (Or.inr availability) true
    rw [←anchor,Int.cast_natCast] at stored
    exact stored
  · intro U mem
    have lift := cell.product disjoint primes cert mem (by omega)
    rw [Nat.one_mul] at lift
    exact readAt_sound trimPos prior (reach _) lift cap_nonnegative weights
  · intro U mem
    exact readAt_sound trimPos prior (reach _) (cell.product disjoint primes cert mem fits)
      cap_nonnegative weights

def occupied (trim : ℕ) (old : TerminalWords) (initial : Bool)
    (Q level s m a b M : ℕ) (g : Group) : ℤ :=
  occupiedPrice Q M g (old.marks m s true)
    (readAt trim old initial level (s+g.score) (occupiedResidual a b M) false)

theorem occupied_sound {trim Q cap n A lower level d s m a b M : ℕ} {initial : Bool}
    {base P B : Finset ℕ} {w : ℕ→ℝ} {g : Group} {old : TerminalWords} {weightCap : ℝ}
    (trimPos : 0 < trim) (prior : Sound trim Q n A lower level initial base P w old)
    (cert : GroupCertificate Q cap B g 1) (hQ : 0<Q) (positive : 0<M)
    (disjoint : Disjoint (base∪P) B) (primes : ∀ p∈base∪P,p.Prime)
    (previous : level ≤ g.score) (hasStart : initial=true ∨ 0<level)
    (channel : m<4) (live : (m+1)*g.score ≤ s) (fits : s+g.score ≤ terminalHigh)
    (cell : TerminalCell lower ((base∪P)∪B) d s)
    (cap_nonnegative : 0 ≤ weightCap) (weights : ∀ p∈P,0 ≤ w p ∧ w p ≤ weightCap)
    (blockMark : ∀ p∈B,w p=b) (count : ∀ x∈halfInterval n A, d ∣ x → (hits B x).card ≤ M)
    (anchor : (a:ℤ)=residual trim s m) (ordered : b ≤ a) (room : g.score ≤ cap) :
    signed Q n A d (jointWeight n A base (P∪B) w (residual trim s m)) true ≤
      occupied trim old initial Q level s m a b M g := by
  rw [←anchor,Int.cast_natCast,occupied]
  have availability : (m+1)*level ≤ s := (Nat.mul_le_mul_left _ previous).trans live
  have levelFits : level ≤ s := (Nat.le_mul_of_pos_left _ (by omega)).trans availability
  apply occupied_mark_word hQ positive room cert (disjoint.mono_left subset_union_right)
    (fun p hp => cell.coprime p (mem_union_right _ hp)) w (fun p hp => (weights p hp).1)
    blockMark ordered count
  · have stored := prior.marked cell.previous channel (Or.inr availability) true
    rw [←anchor,Int.cast_natCast] at stored
    exact stored
  · intro U mem
    have lift := cell.product disjoint primes cert mem (by simpa only [Nat.one_mul] using fits)
    rw [Nat.one_mul] at lift
    exact readAt_sound trimPos prior (hasStart.imp_right (fun pos =>
      ⟨pos,levelFits.trans (Nat.le_add_right ..)⟩)) lift cap_nonnegative weights

theorem residual_child {trim s m j v : ℕ} (hv : 2*trim ≤ v) :
    residual trim (s+j*v) (m+j) = residual trim s m-(j:ℤ)*(v-2*trim:ℕ) := by
  unfold residual
  rw [Int.natCast_sub hv]
  push_cast
  ring

def truncated (trim : ℕ) (old : TerminalWords) (baseWords : Table) (initial up : Bool)
    (Q previousWeight s m degree : ℕ) (g : Group) (correction : ℤ) : ℤ :=
  (∑ j ∈ range (degree+1),
    term Q g (fun i => childAt trim old baseWords initial previousWeight
      (s+i*g.score) (m+i) (flip up i)) j)+correction

theorem truncated_sound {trim Q cap n A lower level d s m degree previousWeight : ℕ}
    {initial up : Bool} {base P B : Finset ℕ} {w : ℕ→ℝ} {g : Group} {old : TerminalWords}
    (prior : Sound trim Q n A lower level initial base P w old)
    (cert : GroupCertificate Q cap B g 1) (hQ : 0<Q)
    (disjoint : Disjoint (base∪P) B) (primes : ∀ p∈base∪P,p.Prime)
    (previous : level ≤ g.score) (live : (m+1)*g.score ≤ s) (large : 2*trim ≤ g.score)
    (fits : s+degree*g.score ≤ terminalHigh) (room : degree*g.score ≤ cap)
    (cell : TerminalCell lower ((base∪P)∪B) d s)
    (weights : ∀ p∈P,0≤w p ∧ w p≤previousWeight)
    (blockMark : ∀ p∈B,w p=(g.score-2*trim:ℕ)) (valid : legal up degree B.card)
    (baseWords : Table) (baseBound : ∀ {e t}, TerminalCell lower base e t →
      hardMass Q n A e base ≤ baseWords.pos t)
    (correction : ℤ) (nonnegative : 0 ≤ correction)
    (extra : degree<B.card → 0<((degree+1:ℕ):ℤ)*(g.score-2*trim:ℕ)-residual trim s m →
      s+(degree+1)*g.score≤terminalHigh ∧ (degree+1)*g.score≤cap ∧
      (((degree+1:ℕ):ℤ)*(g.score-2*trim:ℕ)-residual trim s m)*
        addterm Q g (old.hard.pos (s+(degree+1)*g.score)) (degree+1)≤correction) :
    signed Q n A d (jointWeight n A base (P∪B) w (residual trim s m)) up ≤
      truncated trim old baseWords initial up Q previousWeight s m degree g correction := by
  unfold truncated
  apply marked_truncation_word up degree (disjoint.mono_left subset_union_right)
    w (fun p hp => (weights p hp).1) (residual trim s m) ((g.score-2*trim:ℕ):ℤ)
    (by positivity) (fun p hp => by simpa only [Int.cast_natCast] using blockMark p hp)
    cert hQ (fun p hp => cell.coprime p (mem_union_right _ hp)) valid room _ correction nonnegative
  · intro i hi U inLayer
    have childAddress : s+i*g.score≤terminalHigh :=
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _).trans fits
    have child := cell.product disjoint primes cert inLayer childAddress
    have available : (m+i+1)*level ≤ s+i*g.score := calc
      _ ≤ (m+i+1)*g.score := Nat.mul_le_mul_left _ previous
      _ = (m+1)*g.score+i*g.score := by ring
      _ ≤ s+i*g.score := Nat.add_le_add_right live _
    have bound := childAt_sound (up:=flip up i) prior child (Or.inr available) weights
      baseWords (baseBound child.previous)
    rw [residual_child large,Int.cast_sub,Int.cast_mul,Int.cast_natCast] at bound
    simpa only [Int.cast_natCast] using bound
  · intro count charged
    obtain ⟨fitsExtra,roomExtra,fee⟩ := extra count charged
    refine ⟨old.hard.pos (s+(degree+1)*g.score),roomExtra,?_,fee⟩
    intro U inLayer
    exact (prior.hard (cell.product disjoint primes cert inLayer fitsExtra)).1

def correction (trim : ℕ) (old : TerminalWords) (Q s m degree : ℕ) (g : Group) : ℤ :=
  if degree<g.size then
    max 0 (((degree+1:ℕ):ℤ)*(g.score-2*trim:ℕ)-residual trim s m)*
      addterm Q g (old.hard.pos (s+(degree+1)*g.score)) (degree+1)
  else 0

theorem correction_sound {trim Q n A lower level s m degree : ℕ}
    {initial : Bool} {base P B : Finset ℕ} {w : ℕ→ℝ} {g : Group} {old : TerminalWords}
    (prior : Sound trim Q n A lower level initial base P w old)
    (cert : GroupCertificate Q terminalHigh B g 1) (hQ : 0<Q)
    (starts : 33536-lower ≤ s) (room : degree*g.score ≤ terminalHigh)
    (extraRoom : degree<g.size → 0<((degree+1:ℕ):ℤ)*(g.score-2*trim:ℕ)-residual trim s m →
      s+(degree+1)*g.score ≤ terminalHigh) :
    0 ≤ correction trim old Q s m degree g ∧
      (degree<B.card → 0<((degree+1:ℕ):ℤ)*(g.score-2*trim:ℕ)-residual trim s m →
        s+(degree+1)*g.score ≤ terminalHigh ∧ (degree+1)*g.score ≤ terminalHigh ∧
        (((degree+1:ℕ):ℤ)*(g.score-2*trim:ℕ)-residual trim s m)*
          addterm Q g (old.hard.pos (s+(degree+1)*g.score)) (degree+1) ≤
            correction trim old Q s m degree g) := by
  let gap := ((degree+1:ℕ):ℤ)*(g.score-2*trim:ℕ)-residual trim s m
  let t := s+(degree+1)*g.score
  have word_nonnegative (fits : t ≤ terminalHigh) : 0 ≤ old.hard.pos t := by
    have exponentPositive : 0 < (2:ℕ)^(t-(33536-lower)) := Nat.pow_pos (by decide)
    have cell : TerminalCell lower (base∪P) 1 t :=
      ⟨by decide,fits,starts.trans (Nat.le_add_right ..),by rw [one_pow]; omega,
        fun _ _ => Nat.coprime_one_left _⟩
    have mass : 0 ≤ hardMass Q n A 1 (base∪P) := by
      unfold hardMass signed multiples
      simp only [sign,ite_true,one_mul]
      refine mul_nonneg (by positivity) (sum_nonneg fun x _ => ?_)
      split <;> first | exact hardWeight_nonneg _ _ _ _ | exact le_rfl
    exact_mod_cast (mass.trans (prior.hard cell).1)
  refine ⟨?_,?_⟩
  · unfold correction
    split
    next further =>
      change 0 ≤ max 0 gap * addterm Q g (old.hard.pos t) (degree+1)
      by_cases positive : 0<gap
      · exact mul_nonneg (le_max_left _ _)
          (HalfJoint.addterm_nonneg hQ (word_nonnegative (extraRoom further positive)))
      · rw [max_eq_left (le_of_not_gt positive),zero_mul]
    next => exact le_rfl
  · intro size positive
    have further : degree<g.size := by
      by_contra! full
      have fit := (Nat.mul_le_mul_right _ full).trans room
      exact (not_lt_of_ge ((cert.full fit).trans full)) size
    have fits := extraRoom further positive
    refine ⟨fits,by omega,?_⟩
    unfold correction
    rw [ite_eq_left further,max_eq_right positive.le]

def fallbackAt (trim : ℕ) (base updated : Table) (s m weight : ℕ) (up : Bool) : ℤ :=
  let a := residual trim s m
  if up then (weight:ℤ)*base.pos s+linear (a-weight) (updated.pos s) (updated.neg s)
  else linear (-a) (updated.pos s) (updated.neg s)

theorem fallbackAt_sound {trim Q n A d s m weight : ℕ} {up : Bool}
    {base P : Finset ℕ} (w : ℕ→ℝ) (baseWords hard : Table)
    (weights : ∀ p∈P,0≤w p ∧ w p≤weight)
    (baseMass : hardMass Q n A d base ≤ baseWords.pos s)
    (positive : hardMass Q n A d (base∪P) ≤ hard.pos s)
    (negative : -hardMass Q n A d (base∪P) ≤ hard.neg s) :
    signed Q n A d (jointWeight n A base P w (residual trim s m)) up ≤
      fallbackAt trim baseWords hard s m weight up := by
  have cap : ∀ p∈P,0≤w p ∧ w p≤((weight:ℤ):ℝ) := by simpa only [Int.cast_natCast] using weights
  have pair := marked_fallback_words (a:=residual trim s m) w
    (show (0:ℤ) ≤ weight by positivity) cap baseMass positive negative
  cases up
  · exact pair.2
  · exact pair.1

def neighborAt (trim : ℕ) (hard : Table) (s : ℕ) (earlier : ℤ) (up : Bool) : ℤ :=
  earlier+linear (if up then 2*(trim:ℤ) else -(2*(trim:ℤ))) (hard.pos s) (hard.neg s)

theorem neighborAt_sound {trim Q n A d s m : ℕ} {up : Bool} {base P : Finset ℕ}
    (w : ℕ→ℝ) (hard : Table) (earlier : ℤ)
    (bound : signed Q n A d (jointWeight n A base P w (residual trim s m)) up ≤ earlier)
    (positive : hardMass Q n A d (base∪P) ≤ hard.pos s)
    (negative : -hardMass Q n A d (base∪P) ≤ hard.neg s) :
    signed Q n A d (jointWeight n A base P w (residual trim s (m+1))) up ≤
      neighborAt trim hard s earlier up := by
  have moved := signed_at_translated_word (target:=residual trim s (m+1)) w up bound positive negative
  have shift : residual trim s m+2*(trim:ℤ)-residual trim s m=2*(trim:ℤ) := by ring
  rw [residual_next,shift] at moved
  simpa only [neighborAt,residual_next] using moved

def truncationAvailable (trim : ℕ) (g : Group) (s m j : ℕ) (up : Bool) : Prop :=
  j ≤ stageDegree g s ∧ legal up j g.size ∧
    (j < g.size → residual trim s m < ((j+1:ℕ):ℤ)*(g.score-2*trim:ℕ) → j+1 ≤ stageDegree g s)

instance (trim : ℕ) (g : Group) (s m j : ℕ) (up : Bool) : Decidable (truncationAvailable trim g s m j up) := by
  unfold truncationAvailable
  infer_instance

def truncationOffers (trim : ℕ) (old : TerminalWords) (base : Table) (initial up : Bool)
    (Q previousWeight s m : ℕ) (g : Group) : List ℤ :=
  ((List.range (stageDegree g s+1)).filter (fun j => decide (truncationAvailable trim g s m j up))).map
    (fun j => truncated trim old base initial up Q previousWeight s m j g (correction trim old Q s m j g))

def occupancyOffers (trim : ℕ) (old : TerminalWords) (initial up : Bool) (Q level s m M : ℕ) (g : Group) : List ℤ :=
  let b := g.score-2*trim
  let a := (residual trim s m).toNat
  if up=true ∧ (b:ℤ) ≤ residual trim s m then
    (if s+g.score ≤ terminalHigh then [occupied trim old initial Q level s m a b M g] else []) ++
      (if 2 ≤ stageDegree g s then
        [quadratic trim old initial Q 2 level s m a b M g, quadratic trim old initial Q 3 level s m a b M g]
       else [])
  else []

def localMark (trim : ℕ) (old : TerminalWords) (base nextHard : Table) (initial up : Bool)
    (Q level previousWeight s m M : ℕ) (g : Group) : ℤ :=
  let offers := truncationOffers trim old base initial up Q previousWeight s m g ++
    occupancyOffers trim old initial up Q level s m M g
  offers.foldl min (fallbackAt trim base nextHard s m (g.score-2*trim) up)

def nextMark (trim : ℕ) (offersAt : ℕ→ℕ→Bool→ℤ) (hard : Table) : ℕ→ℕ→Bool→ℤ
  | 0,s,up => offersAt 0 s up
  | m+1,s,up => min (offersAt (m+1) s up) (neighborAt trim hard s (nextMark trim offersAt hard m s up) up)

def advance (trim : ℕ) (old : TerminalWords) (base : Table) (initial : Bool)
    (Q level previousWeight M : ℕ) (g : Group) : TerminalWords :=
  let hard := terminalHardAfter Q M g old.hard
  ⟨hard,nextMark trim (fun m s up => localMark trim old base hard initial up Q level previousWeight s m M g) hard⟩

set_option maxRecDepth 60000 in
theorem advance_sound {trim Q n A lower level previousWeight M : ℕ}
    {initial : Bool} {base P B : Finset ℕ} {w : ℕ→ℝ} {g : Group}
    {old : TerminalWords} (trimPos : 0 < trim) (prior : Sound trim Q n A lower level initial base P w old)
    (cert : GroupCertificate Q terminalHigh B g 1) (hQ : 0 < Q) (positive : 0 < M)
    (disjoint : Disjoint (base∪P) B) (primes : ∀ p∈base∪P,p.Prime)
    (prev : level ≤ g.score) (hasStart : initial=true ∨ 0 < level)
    (large : 2*trim ≤ g.score)
    (complete : g.size*g.score ≤ terminalHigh → B.card=g.size)
    (weights : ∀ p∈P,0 ≤ w p ∧ w p ≤ previousWeight) (previous_le : previousWeight ≤ g.score-2*trim)
    (mark : ∀ p∈B,w p=(g.score-2*trim:ℕ))
    (count : ∀ x∈halfInterval n A,(hits B x).card ≤ M)
    (baseWords : Table) (baseBound : ∀ {e t},TerminalCell lower base e t →
      hardMass Q n A e base ≤ baseWords.pos t) :
    Sound trim Q n A lower g.score false base (P∪B) w (advance trim old baseWords initial Q level previousWeight M g) := by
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
    let value (i : ℕ) := signed Q n A d (jointWeight n A base (P∪B) w (residual trim s i)) up
    have cap : ∀ p∈P,0 ≤ w p ∧ w p ≤ ((g.score-2*trim:ℕ):ℝ) := fun p hp =>
      ⟨(weights p hp).1,(weights p hp).2.trans (Nat.cast_le.mpr previous_le)⟩
    have newCap : ∀ p∈P∪B,0 ≤ w p ∧ w p ≤ ((g.score-2*trim:ℕ):ℝ) := by
      intro p hp
      rcases mem_union.mp hp with old | fresh
      · exact cap p old
      · rw [mark p fresh]
        exact ⟨Nat.cast_nonneg _,le_rfl⟩
    have localProof (i : ℕ) (channel : i < 4) (live : (i+1)*g.score ≤ s) :
        value i ≤ localMark trim old baseWords hardWords initial up Q level previousWeight s i M g := by
      unfold localMark
      apply fold_min_bound
      · exact fallbackAt_sound w baseWords hardWords newCap (baseBound joined.previous.previous)
          newHard.1 newHard.2
      · intro word stored
        rcases List.mem_append.mp stored with ordinary | occupied
        · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ordinary
          have allowed := of_decide_eq_true (List.mem_filter.mp hj).2
          obtain ⟨boundedDegree,legalSize,hasRoom⟩ := allowed
          have fits := depth_fits cert.score_pos cell.live boundedDegree
          have room : j*g.score ≤ terminalHigh := (Nat.le_add_left _ _).trans fits
          have legalActual : legal up j B.card := legalSize.imp_right (fun eq =>
            eq.trans (complete (eq ▸ room)).symm)
          have correction := correction_sound prior cert hQ cell.starts room (fun size excess =>
            depth_fits cert.score_pos cell.live (hasRoom size (by linarith only [excess])))
          exact truncated_sound prior cert hQ disjoint primes prev live large fits room joined
            weights mark legalActual baseWords baseBound _ correction.1 correction.2
        · by_cases available : up=true ∧ ((g.score-2*trim:ℕ):ℤ) ≤ residual trim s i
          · rw [occupancyOffers,ite_eq_left available] at occupied
            obtain ⟨rfl,order⟩ := available
            let a := (residual trim s i).toNat
            let b := g.score-2*trim
            have anchor : (a:ℤ)=residual trim s i := Int.toNat_of_nonneg ((Int.natCast_nonneg b).trans order)
            have ordered : b ≤ a := by omega
            rcases List.mem_append.mp occupied with one | two
            · by_cases fits : s+g.score ≤ terminalHigh
              · rw [ite_eq_left fits] at one
                obtain rfl := List.mem_singleton.mp one
                exact occupied_sound trimPos prior cert hQ positive disjoint primes prev hasStart channel live fits
                  joined (Nat.cast_nonneg _) (weightCap:=previousWeight) weights mark
                  (fun x hx _ => count x hx) anchor ordered ((Nat.le_add_left _ _).trans fits)
              · simp [fits] at one
            · by_cases allowed : 2 ≤ stageDegree g s
              · rw [ite_eq_left allowed] at two
                have fits := depth_fits cert.score_pos cell.live allowed
                have room : 2*g.score ≤ terminalHigh := (Nat.le_add_left _ _).trans fits
                simp only [List.mem_cons,List.not_mem_nil,or_false] at two
                rcases two with rfl|rfl
                · exact quadratic_sound trimPos prior cert hQ (by decide : 0 < 2) disjoint primes prev hasStart
                    channel live fits joined (Nat.cast_nonneg _) (weightCap:=previousWeight) weights mark
                    (fun x hx _ => count x hx) anchor ordered room
                · exact quadratic_sound trimPos prior cert hQ (by decide : 0 < 3) disjoint primes prev hasStart
                    channel live fits joined (Nat.cast_nonneg _) (weightCap:=previousWeight) weights mark
                    (fun x hx _ => count x hx) anchor ordered room
              · simp [allowed] at two
          · simp [occupancyOffers,available] at occupied
    change value m ≤ nextMark trim
      (fun i t sign => localMark trim old baseWords hardWords initial sign Q level previousWeight t i M g) hardWords m s up
    induction m with
    | zero => exact localProof 0 channel active
    | succ i ih =>
      rw [nextMark.eq_2,Int.cast_min]
      have previousActive := (Nat.mul_le_mul_right g.score (Nat.le_succ (i+1))).trans active
      exact le_min (localProof (i+1) channel active)
        (neighborAt_sound w hardWords _ (ih (by omega) (Or.inr previousActive) previousActive)
          newHard.1 newHard.2)


#print axioms advance_sound

def markAt (trim : ℕ) (old : TerminalWords) (base : Table) (initial up : Bool)
    (Q level previousWeight M : ℕ) (g : Group) (s m : ℕ) : ℤ :=
  let bounds := hardAt Q M g old.hard s
  let hard : Table := ⟨fun _ => bounds.1,fun _ => bounds.2⟩
  nextMark trim (fun j t u => localMark trim old base hard initial u Q level previousWeight t j M g)
    hard m s up

theorem advance_mark_local (trim : ℕ) (old : TerminalWords) (base : Table) (initial up : Bool)
    (Q level previousWeight M : ℕ) (g : Group) {s : ℕ} (fits : s ≤ terminalHigh) (m : ℕ) :
    (advance trim old base initial Q level previousWeight M g).marks m s up =
      markAt trim old base initial up Q level previousWeight M g s m := by
  obtain ⟨pos,neg⟩ := terminalHardAfter_at Q M g old.hard fits
  dsimp only [advance,markAt]
  induction m with
  | zero => simp only [nextMark.eq_1,localMark,fallbackAt,pos,neg]
  | succ m ih =>
    simp only [nextMark.eq_2,ih]
    simp only [localMark,fallbackAt,neighborAt,pos,neg]

def advanceLocal (trim : ℕ) (old : TerminalWords) (base : Table) (initial : Bool)
    (Q level previousWeight M : ℕ) (g : Group) : TerminalWords :=
  ⟨⟨fun s => (hardAt Q M g old.hard s).1,fun s => (hardAt Q M g old.hard s).2⟩,
    fun m s up => markAt trim old base initial up Q level previousWeight M g s m⟩

theorem advanceLocal_sound {trim Q n A lo level previousWeight M : ℕ} {initial : Bool}
    {base P : Finset ℕ} {w : ℕ → ℝ} {g : Group} {old : TerminalWords} {baseWords : Table}
    (known : Sound trim Q n A lo g.score false base P w
      (advance trim old baseWords initial Q level previousWeight M g)) :
    Sound trim Q n A lo g.score false base P w
      (advanceLocal trim old baseWords initial Q level previousWeight M g) := by
  constructor
  · intro d s cell
    obtain ⟨pos,neg⟩ := terminalHardAfter_at Q M g old.hard cell.live
    simpa only [advance,advanceLocal,pos,neg] using known.hard cell
  · intro d s m cell channel live up
    have equal := advance_mark_local trim old baseWords initial up Q level previousWeight M g cell.live m
    simpa only [advanceLocal,equal] using known.marked cell channel live up

#print axioms advanceLocal_sound

end OppermannP2.HalfTerminalQuadratic.Rebate

namespace OppermannP2.HalfTerminalQuadratic.Rebate800Schedule

open Finset LegendreP2 LegendreP2.FiniteSieve HalfJoint
open SieveMass (halfInterval)
open LegendreP2.Joint (hits)
open private bank_block from OppermannP2.HalfTerminalQuadraticRebate800Schedule

private theorem block_card {j : ℕ} (needed : (group j).size*(group j).score ≤ terminalHigh) :
    (block j).card=(group j).size := by
  by_cases bank : j < 1312
  · rw [bank_block bank,group,ite_eq_left bank]
    simpa only [group,ite_eq_left bank] using CompressedSchedule.block_card (j:=j) (by simpa [group,bank] using needed)
  · have raw : group j=Implicit.group Grid.Q terminalHigh (cutAt j) (cutAt (j+1)) := by simp [group,bank]
    rw [raw] at needed
    have positive := (certified j).score_pos
    rw [raw] at positive
    change 0 < Implicit.label (cutAt (j+1)) at positive
    exact False.elim ((Nat.lt_mul_div_succ terminalHigh positive).not_ge
      (by simpa [Implicit.group,Nat.mul_comm] using needed))

private theorem hitCap_pos {j : ℕ} (within : j < count) (nonempty : 0 < (group j).size) : 0 < hitCap j := by
  have lower : 0 < minScore j := by
    unfold minScore Implicit.lowerLabel cutAt ImplicitBlock.pad
    split_ifs <;> omega
  have bound := cutAt_mono within.le
  rw [show cutAt count=8192 by decide] at bound
  have upper : minScore j ≤ 2*31296 := by
    unfold minScore Implicit.lowerLabel
    split_ifs <;> omega
  unfold hitCap
  split
  · exact lt_min (Nat.div_pos upper lower) nonempty
  · exact Nat.div_pos upper lower

/-- Advance an arbitrary recorded prefix by one scheduled nonempty rebate-800 group. -/
theorem advance_sound_from {n A lo hi previous j : ℕ} {old : TerminalWords} {baseWords : Table}
    (within : j < count) (nonempty : 0 < (group j).size)
    (order : previous ≤ j) (unchanged : markedAt previous=markedAt j)
    (band : InFiniteScore lo hi n) (scope : hi ≤ 31296) (side : A=n^2 ∨ A=n*(n+1))
    (prior : Rebate.Sound 400 Grid.Q n A lo (level previous) (decide (previous=0)) (priorAt 0) (markedAt previous) weight old)
    (baseBound : ∀ {d s},TerminalCell lo (priorAt 0) d s → hardMass Grid.Q n A d (priorAt 0) ≤ baseWords.pos s) :
    Rebate.Sound 400 Grid.Q n A lo (level (j+1)) false (priorAt 0) (markedAt (j+1)) weight
      (Rebate.advance 400 old baseWords (decide (previous=0)) Grid.Q (level previous)
        (level previous-800) (hitCap j) (group j)) := by
  rw [unchanged] at prior
  have disjoint : Disjoint (priorAt 0∪markedAt j) (block j) := by rw [markedAt_union]; exact priorAt_disjoint j
  have oldPrimes (p : ℕ) (member : p∈priorAt 0∪markedAt j) : p.Prime := by
    rw [mem_union,priorAt_zero] at member
    exact member.elim (fun h => (Nat.mem_primesBelow.mp h).2) (fun h => (marks_at within.le h).1)
  have next : level previous ≤ (group j).score :=
    (level_mono (order.trans (Nat.le_succ j))).trans_eq (group_score _).symm
  have start : decide (previous=0)=true ∨ 0 < level previous := by
    by_cases zero : previous=0
    · exact Or.inl (by simp [zero])
    · exact Or.inr ((show 0 < level 1 by decide).trans_le (level_mono (by omega : 1 ≤ previous)))
  have enough : 800 ≤ (group j).score := by
    rw [group_score]
    exact (show 800 ≤ level 1 by decide).trans (level_mono (by omega : 1 ≤ j+1))
  have weights (p : ℕ) (oldMember : p∈markedAt j) : 0 ≤ weight p ∧ weight p ≤ ((level previous-800:ℕ):ℝ) := by
    rw [←unchanged] at oldMember
    obtain ⟨seen,notBase⟩ := mem_sdiff.mp oldMember
    obtain ⟨i,earlier,inGroup⟩ := enters_before seen notBase
    have ordered := level_mono (show i+1 ≤ previous by omega)
    rw [weight_on_block ((earlier.trans_le order).trans within) inGroup,group_score]
    exact ⟨Nat.cast_nonneg _,by exact_mod_cast Nat.sub_le_sub_right ordered 800⟩
  have sound := Rebate.advance_sound (trim:=400) (previousWeight:=level previous-800)
    (by decide) prior (certified j) (by decide) (hitCap_pos within nonempty)
    disjoint oldPrimes next start enough block_card weights (Nat.sub_le_sub_right next _)
    (fun _ h => weight_on_block within h) (fun _ h => hits_le band scope side h) baseWords baseBound
  simpa only [group_score,markedAt_step] using sound

#print axioms advance_sound_from

end OppermannP2.HalfTerminalQuadratic.Rebate800Schedule
