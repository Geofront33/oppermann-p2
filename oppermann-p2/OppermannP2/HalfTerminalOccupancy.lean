import OppermannP2.HalfTerminalBatch

/-! The first-order terminal offer as a uniform specialization of the batch bound. -/

namespace OppermannP2.HalfTerminalQuadratic

open Finset LegendreP2 LegendreP2.Joint
open LegendreP2.FiniteSieve (Group addterm ceilZ ceilZ_bound sign)
open LegendreP2.BlockSieve (divisor)
open LegendreP2.Greaves (GroupCertificate)
open HalfGreaves.Recurrence (hardWeight hardWeight_nonneg multiples layer subset_layer)
open HalfJoint (hardMass hard_union jointWeight signed signed_layer_cost width)
open SieveMass (halfInterval)
open private update from LegendreP2.Joint
open private oldWeight_actual newWeight_actual from OppermannP2.HalfTerminalQuadraticMass
open private enclosure from LegendreP2.DirectJointCandidates

def occupiedResidual (a b M : ℕ) : ℕ := min a ((a-b)*M)

private theorem residual_uniform {a b M : ℕ} (positive : 0 < M) :
    HalfTerminalBatch.residual a M M 1 b = occupiedResidual a b M := by
  unfold HalfTerminalBatch.residual occupiedResidual
  rw [Nat.mul_div_cancel _ positive, Nat.div_one]

theorem occupied_mark_upper {P B : Finset ℕ} {a b M m : ℕ} (disjoint : Disjoint P B)
    (w : ℕ→ℝ) (nonnegative : ∀ p∈P,0 ≤ w p) (mark : ∀ p∈B,w p=b)
    (positive : 0<M) (ordered : b ≤ a) (count : (hits B m).card ≤ M) :
    actual (P∪B) w m a ≤ actual P w m a-((hits B m).card:ℝ)/M*actual P w m (occupiedResidual a b M) := by
  let H := hits B m
  let oldEmpty := decide ((hits P m).card=0)
  let weight := singleWeight (hits P m) w
  have nonnegativeWeight : 0 ≤ weight := by
    unfold weight singleWeight
    split
    · exact sum_nonneg (fun p hp => nonnegative p (mem_filter.mp hp).1)
    · exact le_rfl
  have capacity : (∑ _p∈H,(1:ℕ)) ≤ M := by simpa [H] using count
  have bound := HalfTerminalBatch.marked_upper H oldEmpty (fun _ => 1) (fun _ => b) (a:=a)
    positive positive nonnegativeWeight (fun _ => capacity) (fun _ => capacity)
  have clipped : HalfTerminalBatch.clippedWeight H oldEmpty a weight (fun _ => (b:ℝ)) =
      newWeight oldEmpty weight a b H.card := by
    have wb : (b:ℝ) ≤ a := by exact_mod_cast ordered
    by_cases none : H.card=0
    · simp only [HalfTerminalBatch.clippedWeight,newWeight,none,ite_true]
    · by_cases one : H.card=1 <;> cases h : oldEmpty <;>
        simp [HalfTerminalBatch.clippedWeight,newWeight,none,one,h,min_eq_right wb]
  rw [clipped,residual_uniform positive] at bound
  simp only [Nat.cast_one] at bound
  have normal : (∑ _p∈H,(1:ℝ)/M*oldWeight oldEmpty weight (occupiedResidual a b M)) =
      (H.card:ℝ)/M*oldWeight oldEmpty weight (occupiedResidual a b M) := by
    rw [sum_const,nsmul_eq_mul]
    ring
  rw [normal] at bound
  unfold oldEmpty weight at bound
  simp only [oldWeight_actual,newWeight_actual] at bound
  rw [update disjoint m w a b mark]
  exact bound

theorem occupied_hard_upper {k M : ℕ} (positive : 0<M) (count : k ≤ M) :
    (if k=0 then (1:ℝ) else 0) ≤ 1-(k:ℝ)/M := by
  by_cases none : k=0
  · simp [none]
  rw [ite_eq_right none]
  apply sub_nonneg.mpr
  apply (div_le_iff₀ (Nat.cast_pos.mpr positive)).mpr
  simpa only [one_mul] using (show (k:ℝ) ≤ M by exact_mod_cast count)

def occupiedPrice (Q M : ℕ) (g : Group) (old one : ℤ) : ℤ :=
  old+ceilZ (addterm Q g one 1) M

private theorem occupied_word {Q cap M n A d : ℕ} {B : Finset ℕ} {g : Group}
    (hQ : 0<Q) (positive : 0<M) (room : g.score≤cap) (cert : GroupCertificate Q cap B g 1)
    (cop : ∀ p∈B,d.Coprime p) {updated prior residual : ℕ→ℝ} {old one : ℤ}
    (point : ∀ m∈halfInterval n A, d∣m → updated m ≤
      prior m-(primeSubsetCount B m 1:ℝ)/M*residual m)
    (oldBound : signed Q n A d prior true ≤ old)
    (child : ∀ U∈B.powersetCard 1,signed Q n A (d*divisor U) residual false ≤ one) :
    signed Q n A d updated true ≤ (occupiedPrice Q M g old one:ℝ) := by
  let support := halfInterval n A
  have raw : multiples support d updated ≤ multiples support d prior-layer support d B 1 residual/M := by
    unfold layer
    rw [←subset_layer support d 1 B residual cop]
    simp only [multiples,div_eq_mul_inv,mul_comm _ ((M:ℝ)⁻¹)]
    rw [mul_sum,←sum_sub_distrib]
    apply sum_le_sum
    intro m hm
    by_cases divides : d∣m
    · simp only [ite_eq_left divides]
      exact (point m hm divides).trans_eq (by ring)
    · simp [divides]
  let C := (Q:ℝ)*((d:ℝ)/width n)
  have cp : 0≤C := by dsimp [C]; positivity
  have layerBound := (signed_layer_cost B cert.primes residual false one child).trans
    (enclosure cert hQ (by simpa only [Nat.one_mul] using room) one)
  simp only [sign,Bool.false_eq_true,ite_false,neg_one_mul] at layerBound
  have rounded := ceilZ_bound (addterm Q g one 1) positive
  have surcharge := (div_le_div_of_nonneg_right layerBound (Nat.cast_nonneg M)).trans rounded
  simp only [signed,sign,ite_true,one_mul] at oldBound ⊢
  change C*multiples support d prior ≤ old at oldBound
  change C*multiples support d updated ≤ _
  have sumBound := (mul_le_mul_of_nonneg_left raw cp).trans_eq
    (by ring : C*(multiples support d prior-layer support d B 1 residual/M)=
      C*multiples support d prior+C*(-layer support d B 1 residual)/M)
  rw [occupiedPrice,Int.cast_add]
  exact sumBound.trans (add_le_add oldBound surcharge)

theorem occupied_mark_word {Q cap n A d a b M : ℕ} {base P B : Finset ℕ} {g : Group}
    (hQ : 0<Q) (positive : 0<M) (room : g.score≤cap) (cert : GroupCertificate Q cap B g 1)
    (disjoint : Disjoint P B) (cop : ∀ p∈B,d.Coprime p) (w : ℕ→ℝ)
    (nonnegative : ∀ p∈P,0≤w p) (mark : ∀ p∈B,w p=b) (ordered : b≤a)
    (count : ∀ m∈halfInterval n A, d∣m → (hits B m).card≤M) {old one : ℤ}
    (oldBound : signed Q n A d (jointWeight n A base P w a) true ≤ old)
    (child : ∀ U∈B.powersetCard 1,signed Q n A (d*divisor U)
      (jointWeight n A base P w (occupiedResidual a b M)) false ≤ one) :
    signed Q n A d (jointWeight n A base (P∪B) w a) true ≤ (occupiedPrice Q M g old one:ℝ) := by
  apply occupied_word hQ positive room cert cop _ oldBound child
  intro m hm divides
  have point := occupied_mark_upper disjoint w nonnegative mark positive ordered (count m hm divides)
  have weighted := mul_le_mul_of_nonneg_left point (hardWeight_nonneg n A base m)
  rw [primeSubsetCount_eq_choose B m _ cert.primes,Nat.choose_one_right]
  unfold jointWeight
  exact weighted.trans_eq (by unfold hits; ring)

theorem occupied_hard_word {Q cap n A d M : ℕ} {P B : Finset ℕ} {g : Group}
    (hQ : 0<Q) (positive : 0<M) (room : g.score≤cap) (cert : GroupCertificate Q cap B g 1)
    (cop : ∀ p∈B,d.Coprime p) (count : ∀ m∈halfInterval n A, d∣m → (hits B m).card≤M)
    {old one : ℤ} (oldBound : hardMass Q n A d P ≤ old)
    (child : ∀ U∈B.powersetCard 1,signed Q n A (d*divisor U) (hardWeight n A P) false ≤ one) :
    hardMass Q n A d (P∪B) ≤ (occupiedPrice Q M g old one:ℝ) := by
  apply occupied_word hQ positive room cert cop _ oldBound child
  intro m hm divides
  have point := mul_le_mul_of_nonneg_left (occupied_hard_upper positive (count m hm divides))
    (hardWeight_nonneg n A P m)
  rw [hard_union,primeSubsetCount_eq_choose B m _ cert.primes,Nat.choose_one_right]
  exact point.trans_eq (by unfold hits; ring)

#print axioms occupied_mark_upper
#print axioms occupied_hard_upper
#print axioms occupied_mark_word
#print axioms occupied_hard_word

end OppermannP2.HalfTerminalQuadratic
