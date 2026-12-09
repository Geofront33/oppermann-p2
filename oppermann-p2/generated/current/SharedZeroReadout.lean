import SharedZeroWords
import RebasedReadout

/-! At width 32, the readout is a function of the physical address and
the chosen stage. The quotient for each score uses the same integer words
as the prime-mass estimate. -/

namespace OppermannP2.FiniteFeeChord.Zero800

open LegendreP2 FiniteSieve HalfJoint
open LegendreP2.Cutpoints (edge)
open HalfJoint.ImplicitGroups (MassEdgeBound)
open HalfTerminalQuadratic.Rebased
open HalfTerminalQuadratic.Shared
open CoupledSingleton (Frame)

noncomputable section

def addressOffer (state : Frame) (t s : ℕ) : ℤ :=
  if t = 0 then ((reference:ℤ)+34-s)*state.hard.pos s
  else state.mark.pos (round32 reference s) + ((32+(round32 reference s-s):ℕ):ℤ)*state.hard.pos s

theorem rawOffer_at_physical {j : ℕ} (live : j ≤ maxRow) (f : Frame) (t k : ℕ) :
    rawOffer reference 0 (rowLo j) (rowHeight j) f t k = addressOffer f t (physical j k) := by
  have width : rowHeight j-rowLo j=32 := by unfold rowHeight; omega
  change rawOffer reference 0 (rowLo j) (rowHeight j) f t k =
    addressOffer f t (offerAddress reference (rowLo j) k)
  by_cases initial : t=0
  · simp only [rawOffer,addressOffer, initial,ite_true,Nat.sub_zero]
    congr 1
    unfold rowHeight offerAddress
    have fits : rowLo j ≤ reference+2 := (head_room live).1.trans (Nat.le_add_right ..)
    push_cast [Nat.cast_sub fits]
    ring
  · simp only [rawOffer,addressOffer,ite_eq_right initial,width]

def HeadOffers (frames : ℕ → Frame) (last a b : ℕ) (head0 head1 : ℕ → ℕ) : Prop :=
  ∀ k, firstScore ≤ k → k < headSplit →
    ∃ t ≤ last, Restart.level 128 t ≤ k ∧
      ∀ j, a ≤ j → j ≤ b → j ≤ maxRow →
        ((b-a:ℕ):ℤ)*addressOffer (frames t) t (physical j k) ≤
          (((b-j)*head0 k+(j-a)*head1 k:ℕ):ℤ)

def TailOffers (frames : ℕ → Frame) (last : ℕ) (tail : ℕ → ℕ) : Prop :=
  ∀ s, tailStart ≤ s → s < reference+34 →
    ∃ t ≤ last, Restart.level 128 t ≤ headSplit ∧
      addressOffer (frames t) t s ≤ (tail (s-tailStart):ℤ)

theorem paid_addresses {j last a b : ℕ} {frames : ℕ → Frame} {head0 head1 tail : ℕ → ℕ}
    (live : j ≤ maxRow) (begin : a ≤ j) (finish : j ≤ b) (width : a < b)
    (head : HeadOffers frames last a b head0 head1) (high : TailOffers frames last tail) :
    PaidAddresses reference 0 (rowLo j) (rowHeight j) frames last (fee a b head0 head1 tail j) := by
  intro k start past
  simp only [Nat.sub_zero] at past ⊢
  have room : 2*headSplit ≤ rowHeight j := by
    have bound := (head_room live).2.1
    unfold rowHeight
    omega
  by_cases h : k < headSplit
  · obtain ⟨t, saved, before, quoted⟩ := head k start h
    refine ⟨t, saved, before, by omega, ?_⟩
    apply raw_paid width
    rw [rawOffer_at_physical live]
    simpa only [numerator, ite_eq_left h] using quoted j begin finish live
  · have identity := physical_tail_index live (Nat.le_of_not_gt h)
    have lower : tailStart ≤ physical j k := by omega
    have upper : physical j k < reference+34 := by
      have fit := (head_room live).1
      unfold physical shiftedAddress rowHeight at *
      omega
    obtain ⟨t, saved, before, quoted⟩ := high (physical j k) lower upper
    refine ⟨t, saved, before.trans (Nat.le_of_not_gt h), by omega, ?_⟩
    apply raw_paid width
    rw [rawOffer_at_physical live]
    have index : physical j k-tailStart = tailOffset j+(k-headSplit) := by omega
    rw [index] at quoted
    simpa only [numerator, ite_eq_right h, ite_eq_left past, Nat.cast_mul] using
      mul_le_mul_of_nonneg_left quoted (Int.natCast_nonneg (b-a))

theorem paid_physical_quote {n A p j last a b : ℕ} {frames : ℕ → Frame} {head0 head1 tail : ℕ → ℕ}
    (live : j ≤ maxRow) (begin : a ≤ j) (finish : j ≤ b) (width : a < b)
    (mass : MassEdgeBound)
    (sound : ∀ t ≤ last, StageSound reference 0 n A (rowLo j-1) t (frames t))
    (head : HeadOffers frames last a b head0 head1) (high : TailOffers frames last tail)
    (prime : p.Prime) (cut : 2^14 ≤ p) (small : (p:ℝ) < edge (rowHeight j)) :
    (p:ℝ)*((Grid.Q:ℝ)/HalfJoint.width n)*
        localFee n A p (2^14:ℕ) (2*rowHeight j:ℕ) (rowHeight j:ℕ)/(rowHeight j:ℕ) ≤
      fee a b head0 head1 tail j (smallScore p) := by
  have geometry : FeeRow reference 0 (rowLo j) (rowHeight j) := by
    unfold maxRow at live
    constructor <;> simp only [rowLo,rowHeight,reference] <;> omega
  simpa only [Nat.sub_zero] using paid_quote geometry (by simp) (by decide)
    mass sound (paid_addresses live begin finish width head high) prime cut (by simpa only [Nat.sub_zero])

#print axioms paid_addresses
#print axioms paid_physical_quote

end
end OppermannP2.FiniteFeeChord.Zero800
