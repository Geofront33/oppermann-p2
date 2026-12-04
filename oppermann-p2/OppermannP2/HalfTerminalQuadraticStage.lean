import OppermannP2.HalfTerminalQuadraticPrice

/-! Transfer of marked addresses across the two layers of a terminal block. -/

namespace OppermannP2.HalfTerminalQuadratic

open Finset LegendreP2.FiniteSieve
open LegendreP2.BlockSieve (divisor)
open LegendreP2.Greaves (GroupCertificate)
open HalfJoint (jointWeight signed hardMass)
open HalfGreaves.Recurrence (hardWeight)
open private product_score from LegendreP2.FiniteSieve

abbrev terminalHigh : ℕ := 33536+511

/-- A terminal table uses addresses offset by the difference between
its reference height and the lower physical score of the row. -/
structure TerminalCell (lower : ℕ) (P : Finset ℕ) (d address : ℕ) : Prop where
  modulus_pos : 0<d
  live : address≤terminalHigh
  starts : 33536-lower≤address
  score : d^128≤2^(address-(33536-lower))
  coprime : ∀ p∈P,d.Coprime p

theorem TerminalCell.previous {lower d address : ℕ} {P B : Finset ℕ}
    (cell : TerminalCell lower (P∪B) d address) : TerminalCell lower P d address :=
  ⟨cell.modulus_pos,cell.live,cell.starts,cell.score,fun p hp => cell.coprime p (mem_union_left _ hp)⟩

theorem TerminalCell.product {lower d address Q cap j : ℕ} {P B U : Finset ℕ} {g : Group}
    (cell : TerminalCell lower (P∪B) d address) (disjoint : Disjoint P B)
    (primes : ∀ p∈P,p.Prime) (cert : GroupCertificate Q cap B g 1)
    (subset : U∈B.powersetCard j) (fits : address+j*g.score≤terminalHigh) :
    TerminalCell lower P (d*divisor U) (address+j*g.score) := by
  obtain ⟨contained,cardinality⟩ := mem_powersetCard.mp subset
  have pos : 0<divisor U := prod_pos (fun p hp => (cert.primes p (contained hp)).pos)
  have productBound := product_score cert.scored contained
  rw [cardinality] at productBound
  refine ⟨Nat.mul_pos cell.modulus_pos pos,fits,cell.starts.trans (Nat.le_add_right ..),?_,?_⟩
  · rw [show address+j*g.score-(33536-lower)=(address-(33536-lower))+j*g.score by
      have start := cell.starts
      omega, mul_pow, pow_add]
    exact Nat.mul_le_mul cell.score productBound
  · intro p hp
    refine Nat.coprime_mul_iff_left.mpr ⟨cell.coprime p (mem_union_left _ hp),?_⟩
    apply Nat.coprime_prod_left_iff.mpr
    intro q hq
    exact (Nat.coprime_primes (cert.primes q (contained hq)) (primes p hp)).mpr
      (fun eq => disjoint_left.mp disjoint hp (eq ▸ contained hq))

theorem hard_stage {Q cap R n A d address lower : ℕ} {P B : Finset ℕ} {g : Group}
    (hQ : 0<Q) (rootPos : 0<R) (room : 2*g.score≤cap)
    (cert : GroupCertificate Q cap B g 1) (disjoint : Disjoint P B) (primes : ∀ p∈P,p.Prime)
    (cell : TerminalCell lower (P∪B) d address) (fits : address+2*g.score≤terminalHigh)
    (before : Table)
    (available : ∀ {e s}, TerminalCell lower P e s →
      hardMass Q n A e P ≤ before.pos s ∧ signed Q n A e (hardWeight n A P) false ≤ before.neg s) :
    hardMass Q n A d (P∪B) ≤
      (price Q R g (before.pos address) (before.neg (address+g.score))
        (before.pos (address+2*g.score)):ℝ) := by
  apply hard_word_sound hQ rootPos room cert (fun p hp => cell.coprime p (mem_union_right _ hp))
  · exact (available cell.previous).1
  · intro U member
    have reaches := cell.product disjoint primes cert member (by omega)
    simpa only [Nat.one_mul] using (available reaches).2
  · intro U member
    exact (available (cell.product disjoint primes cert member fits)).1

theorem marked_stage {Q cap R n A d address lower a b M : ℕ} {base P B : Finset ℕ} {g : Group}
    (hQ : 0<Q) (rootPos : 0<R) (ordered : b≤a) (room : 2*g.score≤cap)
    (cert : GroupCertificate Q cap B g 1) (disjoint : Disjoint (base∪P) B)
    (primes : ∀ p∈base∪P,p.Prime) (w : ℕ→ℝ)
    (nonnegative : ∀ p∈P,0≤w p) (blockMark : ∀ p∈B,w p=b)
    (count : ∀ m∈SieveMass.halfInterval n A, d∣m → (LegendreP2.Joint.hits B m).card≤M)
    (cell : TerminalCell lower ((base∪P)∪B) d address) (fits : address+2*g.score≤terminalHigh)
    (read : ℕ→ℕ→Bool→ℤ)
    (available : ∀ {e s} (r : ℕ) (up : Bool), TerminalCell lower (base∪P) e s →
      signed Q n A e (jointWeight n A base P w r) up ≤ read s r up) :
    signed Q n A d (jointWeight n A base (P∪B) w a) true ≤
      (price Q R g (read address a true) (read (address+g.score) (firstResidual R a b) false)
        (read (address+2*g.score) (secondResidual R a (firstResidual R a b) M) true):ℝ) := by
  apply marked_word_sound hQ rootPos ordered room cert (disjoint.mono_left subset_union_right)
    w nonnegative blockMark (fun p hp => cell.coprime p (mem_union_right _ hp)) count
  · exact available _ _ cell.previous
  · intro U member
    have reaches := cell.product disjoint primes cert member (by omega)
    simpa only [Nat.one_mul] using available _ _ reaches
  · intro U member
    exact available _ _ (cell.product disjoint primes cert member fits)

#print axioms TerminalCell.product
#print axioms hard_stage
#print axioms marked_stage

end OppermannP2.HalfTerminalQuadratic
