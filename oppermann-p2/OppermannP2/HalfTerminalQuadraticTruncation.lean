import OppermannP2.HalfTerminalQuadraticChildren
import OppermannP2.HalfJointClamped

/-! The standard marked truncations use the residuals at their product addresses. -/

namespace OppermannP2.HalfTerminalQuadratic

open Finset LegendreP2.FiniteSieve HalfJoint
open LegendreP2.Greaves (GroupCertificate)
open LegendreP2.Joint.Direct25 (term)
open LegendreP2.BlockSieve (divisor)
open HalfGreaves.Recurrence (hardWeight_nonneg multiples)
open private HalfJoint.addterm_nonneg from OppermannP2.HalfJointClamped

theorem channelResidual_child {s m j v : ℕ} (hv : 944 ≤ v) :
    channelResidual (s+j*v) (m+j) = channelResidual s m-(j:ℤ)*(v-944:ℕ) := by
  unfold channelResidual
  rw [Int.natCast_sub hv]
  push_cast
  ring

def TerminalWords.truncated (old : TerminalWords) (baseWords : Table) (initial up : Bool)
    (Q previousWeight s m degree : ℕ) (g : Group) (correction : ℤ) : ℤ :=
  (∑ j ∈ range (degree+1),
    term Q g (fun i => old.childAt baseWords initial previousWeight
      (s+i*g.score) (m+i) (flip up i)) j)+correction

theorem TerminalWords.truncated_sound {Q cap n A lower level d s m degree previousWeight : ℕ}
    {initial up : Bool} {base P B : Finset ℕ} {w : ℕ→ℝ} {g : Group} {old : TerminalWords}
    (prior : old.Sound Q n A lower level initial base P w)
    (cert : GroupCertificate Q cap B g 1) (hQ : 0<Q)
    (disjoint : Disjoint (base∪P) B) (primes : ∀ p∈base∪P,p.Prime)
    (previous : level ≤ g.score) (live : (m+1)*g.score ≤ s) (large : 944 ≤ g.score)
    (fits : s+degree*g.score ≤ terminalHigh) (room : degree*g.score ≤ cap)
    (cell : TerminalCell lower ((base∪P)∪B) d s)
    (weights : ∀ p∈P,0≤w p ∧ w p≤previousWeight)
    (blockMark : ∀ p∈B,w p=(g.score-944:ℕ)) (valid : legal up degree B.card)
    (baseWords : Table) (baseBound : ∀ {e t}, TerminalCell lower base e t →
      hardMass Q n A e base ≤ baseWords.pos t)
    (correction : ℤ) (nonnegative : 0 ≤ correction)
    (extra : degree<B.card → 0<((degree+1:ℕ):ℤ)*(g.score-944:ℕ)-channelResidual s m →
      s+(degree+1)*g.score≤terminalHigh ∧ (degree+1)*g.score≤cap ∧
      (((degree+1:ℕ):ℤ)*(g.score-944:ℕ)-channelResidual s m)*
        addterm Q g (old.hard.pos (s+(degree+1)*g.score)) (degree+1)≤correction) :
    signed Q n A d (jointWeight n A base (P∪B) w (channelResidual s m)) up ≤
      old.truncated baseWords initial up Q previousWeight s m degree g correction := by
  unfold TerminalWords.truncated
  apply marked_truncation_word up degree (disjoint.mono_left subset_union_right)
    w (fun p hp => (weights p hp).1) (channelResidual s m) ((g.score-944:ℕ):ℤ)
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
    have bound := TerminalWords.childAt_sound (up:=flip up i) prior child (Or.inr available) weights
      baseWords (baseBound child.previous)
    rw [channelResidual_child large,Int.cast_sub,Int.cast_mul,Int.cast_natCast] at bound
    simpa only [Int.cast_natCast] using bound
  · intro count charged
    obtain ⟨fitsExtra,roomExtra,fee⟩ := extra count charged
    refine ⟨old.hard.pos (s+(degree+1)*g.score),roomExtra,?_,fee⟩
    intro U inLayer
    exact (prior.hard (cell.product disjoint primes cert inLayer fitsExtra)).1

def TerminalWords.correction (old : TerminalWords) (Q s m degree : ℕ) (g : Group) : ℤ :=
  if degree<g.size then
    max 0 (((degree+1:ℕ):ℤ)*(g.score-944:ℕ)-channelResidual s m)*
      addterm Q g (old.hard.pos (s+(degree+1)*g.score)) (degree+1)
  else 0

theorem TerminalWords.correction_sound {Q n A lower level s m degree : ℕ}
    {initial : Bool} {base P B : Finset ℕ} {w : ℕ→ℝ} {g : Group} {old : TerminalWords}
    (prior : old.Sound Q n A lower level initial base P w)
    (cert : GroupCertificate Q terminalHigh B g 1) (hQ : 0<Q)
    (starts : 33536-lower ≤ s) (room : degree*g.score ≤ terminalHigh)
    (extraRoom : degree<g.size → 0<((degree+1:ℕ):ℤ)*(g.score-944:ℕ)-channelResidual s m →
      s+(degree+1)*g.score ≤ terminalHigh) :
    0 ≤ old.correction Q s m degree g ∧
      (degree<B.card → 0<((degree+1:ℕ):ℤ)*(g.score-944:ℕ)-channelResidual s m →
        s+(degree+1)*g.score ≤ terminalHigh ∧ (degree+1)*g.score ≤ terminalHigh ∧
        (((degree+1:ℕ):ℤ)*(g.score-944:ℕ)-channelResidual s m)*
          addterm Q g (old.hard.pos (s+(degree+1)*g.score)) (degree+1) ≤
            old.correction Q s m degree g) := by
  let gap := ((degree+1:ℕ):ℤ)*(g.score-944:ℕ)-channelResidual s m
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
  · unfold TerminalWords.correction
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
    unfold TerminalWords.correction
    rw [ite_eq_left further,max_eq_right positive.le]

#print axioms channelResidual_child
#print axioms TerminalWords.truncated_sound
#print axioms TerminalWords.correction_sound

end OppermannP2.HalfTerminalQuadratic
