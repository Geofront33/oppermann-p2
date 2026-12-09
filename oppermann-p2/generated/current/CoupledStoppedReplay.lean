import CoupledRoute

/-! Once the next mark is larger than the residual at an address, stop
reading that address from later prefixes. Before that point the actual
nonnegative marked weight decreases. -/

namespace OppermannP2.CoupledSingleton

open Finset LegendreP2 Joint
open FiniteSieve (sign Table)
open HalfJoint HalfTerminalQuadratic
open HalfGreaves.Recurrence (hardWeight_nonneg multiples)
open private update from LegendreP2.Joint
open private oldWeight_actual newWeight_actual from OppermannP2.HalfTerminalQuadraticMass

theorem pointwise_decreasing {P B : Finset ℕ} {w : ℕ→ℝ} {a b : ℝ}
    (disjoint : Disjoint P B) (prior : ∀ p∈P,0≤w p) (fresh : ∀ p∈B,w p=b)
    (b0 : 0≤b) (before : b≤a) (m : ℕ) : actual (P∪B) w m a ≤ actual P w m a := by
  have old : 0 ≤ singleWeight (hits P m) w := by
    unfold singleWeight
    split
    · exact sum_nonneg fun p hp => prior p (mem_filter.mp hp).1
    · exact le_rfl
  rw [update disjoint m w a b fresh, ←newWeight_actual, ←oldWeight_actual]
  have rule (empty : Bool) (k : ℕ) :
      newWeight empty (singleWeight (hits P m) w) a b k ≤
        oldWeight empty (singleWeight (hits P m) w) a := by
    cases empty
    · simp only [newWeight, oldWeight, Bool.false_eq_true, and_false, ite_false]
      split
      · exact le_rfl
      · exact old
    · simp only [newWeight, oldWeight, ite_true, and_true]
      split
      · exact le_rfl
      · split
        · exact before
        · exact b0.trans before
  exact rule _ _

theorem signed_decreasing {P B base : Finset ℕ} {w : ℕ→ℝ} {a b : ℝ} {Q n A d : ℕ}
    (disjoint : Disjoint P B) (prior : ∀ p∈P,0≤w p) (fresh : ∀ p∈B,w p=b)
    (b0 : 0≤b) (before : b≤a) :
    signed Q n A d (jointWeight n A base (P∪B) w a) true ≤
      signed Q n A d (jointWeight n A base P w a) true := by
  unfold signed
  simp only [sign, ite_true, one_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold multiples
  apply sum_le_sum
  intro m _
  split
  · exact mul_le_mul_of_nonneg_left (pointwise_decreasing disjoint prior fresh b0 before m)
      (hardWeight_nonneg n A base m)
  · exact le_rfl

def Frame.retain (prior supplied : Frame) (center cap : ℤ) : Frame :=
  { supplied with mark := ⟨fun s => if cap≤anchor center s then min (prior.mark.pos s) (supplied.mark.pos s)
                                     else supplied.mark.pos s, supplied.mark.neg⟩ }

theorem Frame.retain_sound {prior next : Frame} {Q n A lower : ℕ} {center prev cap : ℤ}
    {base P B : Finset ℕ} {w : ℕ→ℝ} {kept : ℕ→Prop}
    (disjoint : Disjoint P B) (old_prices : ∀ p∈P,0≤w p) (new_prices : ∀ p∈B,w p=cap)
    (cap0 : 0≤cap) (old : prior.Sound kept Q n A lower center prev base P w)
    (new : next.Sound kept Q n A lower center cap base (P∪B) w) :
    (prior.retain next center cap).Sound kept Q n A lower center cap base (P∪B) w := by
  intro d s cell
  have result := new cell
  refine ⟨result.1,result.2.1,?_⟩
  intro up saved
  cases up
  · exact result.2.2 false saved
  · change _ ≤ ((if cap≤anchor center s then min (prior.mark.pos s) (next.mark.pos s)
                  else next.mark.pos s : ℤ):ℝ)
    by_cases keep : cap≤anchor center s
    · rw [ite_eq_left keep,Int.cast_min]
      have c : TerminalCell lower ((base∪P)∪B) d s := by simpa only [union_assoc] using cell
      have price := (old c.previous).2.2 true saved
      have mono := signed_decreasing (Q:=Q) (n:=n) (A:=A) (d:=d) (base:=base)
        (a:=(anchor center s:ℝ)) (b:=(cap:ℝ))
        disjoint old_prices new_prices (by exact_mod_cast cap0) (by exact_mod_cast keep)
      exact le_min (mono.trans price) (result.2.2 true saved)
    · rw [ite_eq_right keep]
      exact result.2.2 true saved

#print axioms pointwise_decreasing
#print axioms Frame.retain_sound

namespace Route

open HalfTerminalFive HalfTerminalQuadratic.Shared
open HalfJoint.ImplicitGroups (MassEdgeBound)
open private next_level agrees from OppermannP2.HalfTerminalSharedRestart

def stoppedStep (i : ℕ) (f : Frame) : Frame := f.retain (step i f) center (cap (i+1))

theorem stopped_step_sound {i n A lower : ℕ} (mass : MassEdgeBound) {f : Frame}
    (old : f.Sound kept32 Grid.Q n A lower center (cap i) base (selectedAt i) (priceAt i)) :
    (stoppedStep i f).Sound kept32 Grid.Q n A lower center (cap (i+1)) base
      (selectedAt (i+1)) (priceAt (i+1)) := by
  have dis : Disjoint (base∪selectedAt i) (Layout.block (128+i)) := by
    rw [Restart.prior_eq]
    exact Layout.prior_disjoint _
  have prices : ∀ p∈selectedAt i,0≤priceAt (i+1) p := by
    intro p hp
    rw [show priceAt (i+1) p=priceAt i p from agrees hp]
    exact (Restart.marks (by decide) mass p hp).2.2.2.1
  have fresh : ∀ p∈Layout.block (128+i),priceAt (i+1) p=cap (i+1) := by
    intro p hp
    rw [cap,next_level]
    simp only [priceAt, Restart.price, ite_eq_left hp, Int.cast_natCast]
  have prior : f.Sound kept32 Grid.Q n A lower center (cap i) base (selectedAt i) (priceAt (i+1)) :=
    reweight old (fun _ hp => (agrees hp).symm)
  have advanced : (step i f).Sound kept32 Grid.Q n A lower center (cap (i+1)) base
      (selectedAt (i+1)) (priceAt (i+1)) := step_sound mass old
  change (f.retain (step i f) center (cap (i+1))).Sound kept32 Grid.Q n A lower center (cap (i+1))
    base (selectedAt i∪Layout.block (128+i)) (priceAt (i+1))
  exact Frame.retain_sound (dis.mono_left subset_union_right) prices fresh (Int.natCast_nonneg _) prior advanced

structure StoppedReplay (seed : Table) (frames : ℕ→Frame) (last : ℕ) : Prop where
  start : Refines (Frame.seed seed center) (frames 0)
  advance : ∀ i<last, Refines (stoppedStep i (frames i)) (frames (i+1))

theorem StoppedReplay.sound {seed : Table} {frames : ℕ→Frame} {last n A lower : ℕ}
    (cert : StoppedReplay seed frames last) (mass : MassEdgeBound)
    (seedBound : ∀ {d s}, TerminalCell lower base d s →
      hardMass Grid.Q n A d base ≤ seed.pos s ∧ -hardMass Grid.Q n A d base ≤ seed.neg s)
    (i : ℕ) (live : i≤last) :
    (frames i).Sound kept32 Grid.Q n A lower center (cap i) base (selectedAt i) (priceAt i) := by
  induction i with
  | zero =>
    change (frames 0).Sound kept32 Grid.Q n A lower center 0 base ∅ (priceAt 0)
    exact cert.start.sound (Frame.seed_sound _ _ _ seedBound)
  | succ i previous =>
    exact (cert.advance i (Nat.lt_of_succ_le live)).sound
      (stopped_step_sound mass (previous (Nat.le_of_succ_le live)))

#print axioms StoppedReplay.sound

end Route
end OppermannP2.CoupledSingleton
