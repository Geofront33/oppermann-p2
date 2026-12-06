import OppermannP2.HalfTerminalFiveState
import OppermannP2.HalfTerminalFiveReadout

/-! Read a normalized fee from any certified five-column prefix. -/

namespace OppermannP2.HalfTerminalFive

open Finset LegendreP2 LegendreP2.Cutpoints LegendreP2.FiniteSieve HalfJoint
open LegendreP2.Greaves (score)
open HalfTerminalQuadratic (TerminalCell terminalHigh)

noncomputable def State.fee (state : State) (lo hi k : ℕ) : ℕ :=
  let s := referenceAddress lo k
  roundedFee lo hi (state.center true s) (state.hard.pos s).toNat

theorem State.fee_sound_at_anchor {n A lo hi p level : ℕ} {B : Finset ℕ} {w : ℕ → ℝ} {state : State}
    (sound : state.Sound n A lo ((8192:ℕ).primesBelow) B w level)
    (order : lo ≤ hi) (height : 416 < hi) (fit : hi ≤ 33536)
    (prime : p.Prime) (cut : 8192 ≤ p) (atMost : (p:ℝ)<edge (hi-416:ℕ))
    (addressFits : referenceAddress lo (smallScore p) ≤ terminalHigh)
    (live : level ≤ referenceAddress lo (smallScore p)) (room : 2*level+(hi-416) ≤ 2*hi)
    (members : ∀ q ∈ B,q.Prime ∧ q<p ∧ score q<level ∧ score q-832 ≤ w q) :
    (p:ℝ)*((Grid.Q:ℝ)/«width» n)*localFee n A p 8192 (2*hi:ℕ) (hi-416:ℕ)/(hi-416:ℕ) ≤ state.fee lo hi (smallScore p) := by
  let s := referenceAddress lo (smallScore p)
  have cell : TerminalCell lo (((8192:ℕ).primesBelow)∪B) p s := by
    apply reference_cell prime addressFits
    intro q hq
    rcases mem_union.mp hq with small|mark
    · obtain ⟨less,qp⟩ := Nat.mem_primesBelow.mp small
      exact (Nat.coprime_primes prime qp).mpr (ne_of_gt (less.trans_le cut))
    · obtain ⟨qp,less,_⟩ := members q mark
      exact (Nat.coprime_primes prime qp).mpr (ne_of_gt less)
  have clip : (state.hard.pos s:ℝ) ≤ (state.hard.pos s).toNat := by
    exact_mod_cast (show state.hard.pos s ≤ ((state.hard.pos s).toNat:ℤ) by omega)
  exact quote_of_reference_at_anchor order height fit prime atMost room members
    (sound.center cell live true) ((sound.hard cell).1.trans clip)

theorem State.fee_sound {n A lo hi p level : ℕ} {B : Finset ℕ} {w : ℕ → ℝ} {state : State}
    (sound : state.Sound n A lo ((8192:ℕ).primesBelow) B w level)
    (first : 25984 ≤ lo) (order : lo ≤ hi) (last : hi ≤ 29504)
    (prime : p.Prime) (cut : 8192 ≤ p) (atMost : (p:ℝ)<edge (hi-416:ℕ))
    (addressFits : referenceAddress lo (smallScore p) ≤ terminalHigh)
    (live : level ≤ referenceAddress lo (smallScore p)) (room : 2*level+(hi-416) ≤ 2*hi)
    (members : ∀ q ∈ B,q.Prime ∧ q<p ∧ score q<level ∧ score q-832 ≤ w q) :
    (p:ℝ)*((Grid.Q:ℝ)/«width» n)*localFee n A p 8192 (2*hi:ℕ) (hi-416:ℕ)/(hi-416:ℕ) ≤ state.fee lo hi (smallScore p) :=
  State.fee_sound_at_anchor sound order (by omega) (last.trans (by decide)) prime cut atMost
    addressFits live room members

#print axioms State.fee_sound

end OppermannP2.HalfTerminalFive
