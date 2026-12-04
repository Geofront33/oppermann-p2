import OppermannP2.HalfTerminalQuadraticState
import OppermannP2.HalfTerminalOccupancy
import OppermannP2.HalfGreavesHard
import LegendreP2.GreavesSlice

/-! Connect the two signed layer reads to the quadratic stage offer. -/

namespace OppermannP2.HalfTerminalQuadratic

open Finset LegendreP2.FiniteSieve HalfJoint
open LegendreP2.Greaves (GroupCertificate)
open LegendreP2.Joint (hits)
open HalfGreaves.Recurrence (hardWeight hardWeight_nonneg WeightedSound weighted_step softMass)
open SieveMass (halfInterval)
open private hardWeight_union from OppermannP2.HalfGreavesHard

set_option maxRecDepth 8192
attribute [local irreducible] step

def TerminalWords.quadratic (old : TerminalWords) (initial : Bool)
    (Q R level s m a b M : ℕ) (g : Group) : ℤ :=
  price Q R g (old.marks m s true)
    (old.read initial level (s+g.score) (firstResidual R a b) false)
    (old.read initial level (s+2*g.score) (secondResidual R a (firstResidual R a b) M) true)

theorem TerminalWords.quadratic_sound {Q cap R n A lower level d s m a b M : ℕ} {initial : Bool}
    {base P B : Finset ℕ} {w : ℕ→ℝ} {g : Group} {old : TerminalWords} {weightCap : ℝ}
    (prior : old.Sound Q n A lower level initial base P w)
    (cert : GroupCertificate Q cap B g 1) (hQ : 0<Q) (rootPos : 0<R)
    (disjoint : Disjoint (base∪P) B) (primes : ∀ p∈base∪P,p.Prime)
    (previous : level ≤ g.score) (hasStart : initial=true ∨ 0<level)
    (channel : m<4) (live : (m+1)*g.score ≤ s) (fits : s+2*g.score ≤ terminalHigh)
    (cell : TerminalCell lower ((base∪P)∪B) d s)
    (cap_nonnegative : 0 ≤ weightCap) (weights : ∀ p∈P,0 ≤ w p ∧ w p ≤ weightCap)
    (blockMark : ∀ p∈B,w p=b) (count : ∀ x∈halfInterval n A, d ∣ x → (hits B x).card ≤ M)
    (anchor : (a:ℤ)=channelResidual s m) (ordered : b ≤ a) (room : 2*g.score ≤ cap) :
    signed Q n A d (jointWeight n A base (P∪B) w (channelResidual s m)) true ≤ 
      old.quadratic initial Q R level s m a b M g := by
  rw [←anchor,Int.cast_natCast,TerminalWords.quadratic]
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
    exact TerminalWords.read_sound prior (reach _) lift cap_nonnegative weights
  · intro U mem
    exact TerminalWords.read_sound prior (reach _) (cell.product disjoint primes cert mem fits)
      cap_nonnegative weights

def TerminalWords.occupied (old : TerminalWords) (initial : Bool)
    (Q level s m a b M : ℕ) (g : Group) : ℤ :=
  occupiedPrice Q M g (old.marks m s true)
    (old.read initial level (s+g.score) (occupiedResidual a b M) false)

theorem TerminalWords.occupied_sound {Q cap n A lower level d s m a b M : ℕ} {initial : Bool}
    {base P B : Finset ℕ} {w : ℕ→ℝ} {g : Group} {old : TerminalWords} {weightCap : ℝ}
    (prior : old.Sound Q n A lower level initial base P w)
    (cert : GroupCertificate Q cap B g 1) (hQ : 0<Q) (positive : 0<M)
    (disjoint : Disjoint (base∪P) B) (primes : ∀ p∈base∪P,p.Prime)
    (previous : level ≤ g.score) (hasStart : initial=true ∨ 0<level)
    (channel : m<4) (live : (m+1)*g.score ≤ s) (fits : s+g.score ≤ terminalHigh)
    (cell : TerminalCell lower ((base∪P)∪B) d s)
    (cap_nonnegative : 0 ≤ weightCap) (weights : ∀ p∈P,0 ≤ w p ∧ w p ≤ weightCap)
    (blockMark : ∀ p∈B,w p=b) (count : ∀ x∈halfInterval n A, d ∣ x → (hits B x).card ≤ M)
    (anchor : (a:ℤ)=channelResidual s m) (ordered : b ≤ a) (room : g.score ≤ cap) :
    signed Q n A d (jointWeight n A base (P∪B) w (channelResidual s m)) true ≤
      old.occupied initial Q level s m a b M g := by
  rw [←anchor,Int.cast_natCast,TerminalWords.occupied]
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
    exact TerminalWords.read_sound prior (hasStart.imp_right (fun pos =>
      ⟨pos,levelFits.trans (Nat.le_add_right ..)⟩)) lift cap_nonnegative weights

theorem occupied_hard_stage {Q cap M n A d address lower : ℕ} {P B : Finset ℕ} {g : Group}
    (hQ : 0<Q) (positive : 0<M) (room : g.score≤cap)
    (cert : GroupCertificate Q cap B g 1) (disjoint : Disjoint P B) (primes : ∀ p∈P,p.Prime)
    (cell : TerminalCell lower (P∪B) d address) (fits : address+g.score≤terminalHigh)
    (count : ∀ x∈halfInterval n A, d ∣ x → (hits B x).card ≤ M) (before : Table)
    (available : ∀ {e s}, TerminalCell lower P e s →
      hardMass Q n A e P ≤ before.pos s ∧ signed Q n A e (hardWeight n A P) false ≤ before.neg s) :
    hardMass Q n A d (P∪B) ≤
      (occupiedPrice Q M g (before.pos address) (before.neg (address+g.score)):ℝ) := by
  apply occupied_hard_word hQ positive room cert (fun p hp => cell.coprime p (mem_union_right _ hp)) count
  · exact (available cell.previous).1
  · intro U member
    have reaches := cell.product disjoint primes cert member (by simpa only [Nat.one_mul] using fits)
    simpa only [Nat.one_mul] using (available reaches).2

private theorem hard_step_at_absolute {Q n A d s shift top : ℕ} {P B : Finset ℕ} {g : Group}
    (hQ : 0<Q) (cert : GroupCertificate Q top B g 1)
    (disjoint : Disjoint P B) (primes : ∀ p∈P,p.Prime)
    (dPositive : 0<d) (starts : shift ≤ s) (live : s ≤ top)
    (score : d^128≤2^(s-shift)) (coprime : ∀ p∈P∪B,d.Coprime p) (before : Table)
    (available : ∀ {e t}, 0<e → shift≤t → t≤top → e^128≤2^(t-shift) →
      (∀ p∈P,e.Coprime p) →
      hardMass Q n A e P ≤ before.pos t ∧ -hardMass Q n A e P ≤ before.neg t) :
    hardMass Q n A d (P∪B) ≤ (step Q top g before).pos s ∧
      -hardMass Q n A d (P∪B) ≤ (step Q top g before).neg s := by
  have shiftFits : shift ≤ top := starts.trans live
  have smaller : top-shift≤top := Nat.sub_le ..
  have limited : GroupCertificate Q (top-shift) B g 1 :=
    ⟨cert.score_pos,fun h => cert.full (h.trans smaller),cert.primes,cert.scored,
      fun _ h => cert.enclosure _ (h.trans smaller)⟩
  have old : WeightedSound Q (halfInterval n A) (width n) (top-shift)
      P (hardWeight n A P) (LegendreP2.Greaves.slice before shift) := by
    intro e t pos tLive cap cop up
    obtain ⟨upper,lowerBound⟩ := available pos (Nat.le_add_right shift t) (by omega)
      (show e^128≤2^(shift+t-shift) by simpa only [Nat.add_sub_cancel_left] using cap) cop
    unfold hardMass signed at upper lowerBound
    cases up <;>
      simp only [LegendreP2.Greaves.slice,Table.atSign,sign,ite_true,ite_false,
        Bool.false_eq_true,one_mul,softMass] at upper lowerBound ⊢
    · linarith only [lowerBound]
    · linarith only [upper]
  have after := weighted_step limited old (by positivity) (hardWeight_nonneg _ _ _)
    (by norm_num) (by norm_num) hQ primes disjoint.symm
  simp_rw [← hardWeight_union] at after
  rw [LegendreP2.Greaves.step_slice Q top g before shiftFits] at after
  have result := hardMass_bounds after dPositive (s:=s-shift) (by omega) score coprime
  have shifted : shift+(s-shift)=s := Nat.add_sub_of_le starts
  rw [←shifted]
  exact result

/-- The ordinary hard recurrence can be run at the reference addresses,
then restricted to the actual center and modulus of one physical row. -/
theorem terminal_hard_step_sound {Q n A d s lower : ℕ} {P B : Finset ℕ} {g : Group}
    (hQ : 0<Q) (cert : GroupCertificate Q terminalHigh B g 1)
    (disjoint : Disjoint P B) (primes : ∀ p∈P,p.Prime)
    (cell : TerminalCell lower (P∪B) d s) (before : Table)
    (available : ∀ {e t}, TerminalCell lower P e t →
      hardMass Q n A e P ≤ before.pos t ∧ -hardMass Q n A e P ≤ before.neg t) :
    hardMass Q n A d (P∪B) ≤ (step Q terminalHigh g before).pos s ∧
      -hardMass Q n A d (P∪B) ≤ (step Q terminalHigh g before).neg s :=
  hard_step_at_absolute hQ cert disjoint primes cell.modulus_pos cell.starts cell.live
    cell.score cell.coprime before (fun hp hs ht he hc => available ⟨hp,ht,hs,he,hc⟩)

private def hardAfter (top Q M : ℕ) (g : Group) (old : Table) : Table :=
  let ordinary := step Q top g old
  ⟨fun s =>
    let one := old.neg (s+g.score)
    let first := if s+g.score ≤ top then
      min (ordinary.pos s) (occupiedPrice Q M g (old.pos s) one) else ordinary.pos s
    if 2 ≤ g.size ∧ s+2*g.score ≤ top then
      let two := old.pos (s+2*g.score)
      min first (min (price Q 2 g (old.pos s) one two) (price Q 3 g (old.pos s) one two))
    else first, ordinary.neg⟩

def terminalHardAfter (Q M : ℕ) (g : Group) (old : Table) : Table := hardAfter terminalHigh Q M g old

private theorem hardAfter_pos {top Q M s : ℕ} {g : Group} {old : Table} {mass : ℝ}
    (ordinary : mass ≤ (step Q top g old).pos s)
    (occupied : s+g.score ≤ top →
      mass ≤ occupiedPrice Q M g (old.pos s) (old.neg (s+g.score)))
    (quadratic : s+2*g.score ≤ top →
      mass ≤ price Q 2 g (old.pos s) (old.neg (s+g.score)) (old.pos (s+2*g.score)) ∧
      mass ≤ price Q 3 g (old.pos s) (old.neg (s+g.score)) (old.pos (s+2*g.score))) :
    mass ≤ (hardAfter top Q M g old).pos s := by
  have first : mass ≤ ((if s+g.score ≤ top then
      min ((step Q top g old).pos s) (occupiedPrice Q M g (old.pos s) (old.neg (s+g.score)))
      else (step Q top g old).pos s):ℤ) := by
    split
    next fits =>
      rw [Int.cast_min]
      exact le_min ordinary (occupied fits)
    next => exact ordinary
  unfold hardAfter
  dsimp only
  split
  next fits =>
    simp only [Int.cast_min]
    exact le_min first (le_min (quadratic fits.2).1 (quadratic fits.2).2)
  next => exact first

private theorem hardAfter_neg (top Q M : ℕ) (g : Group) (old : Table) :
    (hardAfter top Q M g old).neg = (step Q top g old).neg := rfl

set_option maxRecDepth 60000 in
theorem terminalHardAfter_sound {Q M n A d s lower : ℕ} {P B : Finset ℕ} {g : Group}
    (hQ : 0<Q) (positive : 0<M) (cert : GroupCertificate Q terminalHigh B g 1)
    (disjoint : Disjoint P B) (primes : ∀ p∈P,p.Prime)
    (cell : TerminalCell lower (P∪B) d s)
    (count : ∀ x∈halfInterval n A, d∣x → (hits B x).card≤M) (old : Table)
    (available : ∀ {e t}, TerminalCell lower P e t →
      hardMass Q n A e P ≤ old.pos t ∧ -hardMass Q n A e P ≤ old.neg t) :
    hardMass Q n A d (P∪B) ≤ (terminalHardAfter Q M g old).pos s ∧
      -hardMass Q n A d (P∪B) ≤ (terminalHardAfter Q M g old).neg s := by
  obtain ⟨ordinary,reverse⟩ := terminal_hard_step_sound hQ cert disjoint primes cell old available
  have prior {e t : ℕ} (source : TerminalCell lower P e t) :
      hardMass Q n A e P ≤ old.pos t ∧ signed Q n A e (hardWeight n A P) false ≤ old.neg t := by
    refine ⟨(available source).1,?_⟩
    rw [signed_eq_hard]
    simpa only [sign,Bool.false_eq_true,ite_false,neg_one_mul,hardMass] using (available source).2
  constructor
  · unfold terminalHardAfter
    apply hardAfter_pos ordinary
    · intro fits
      have room : g.score ≤ terminalHigh := (Nat.le_add_left _ _).trans fits
      exact occupied_hard_stage hQ positive room cert disjoint primes cell fits count old prior
    · intro fits
      have room : 2*g.score ≤ terminalHigh := (Nat.le_add_left _ _).trans fits
      exact ⟨hard_stage hQ (by decide : 0<2) room cert disjoint primes cell fits old prior,
        hard_stage hQ (by decide : 0<3) room cert disjoint primes cell fits old prior⟩
  · rw [terminalHardAfter,hardAfter_neg]
    exact reverse

#print axioms TerminalWords.quadratic_sound
#print axioms TerminalWords.occupied_sound
#print axioms occupied_hard_stage
#print axioms terminal_hard_step_sound
#print axioms terminalHardAfter_sound

end OppermannP2.HalfTerminalQuadratic
