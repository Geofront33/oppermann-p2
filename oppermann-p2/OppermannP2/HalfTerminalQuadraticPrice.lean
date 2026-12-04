import OppermannP2.HalfTerminalQuadraticMass

/-! Integer prices for the quadratic candidate in the terminal replay. -/

namespace OppermannP2.HalfTerminalQuadratic

open Finset LegendreP2.FiniteSieve
open LegendreP2.BlockSieve (coeff divisor)
open LegendreP2.Joint (hits)
open LegendreP2.Greaves (GroupCertificate)
open HalfJoint (jointWeight signed width signed_layer_cost hardMass)
open HalfGreaves.Recurrence (layer multiples hardWeight)
open SieveMass (halfInterval)
open private enclosure from LegendreP2.DirectJointCandidates

def price (Q R : ℕ) (g : Group) (initial one two : ℤ) : ℤ :=
  initial+ceilZ (2*addterm Q g one 1) (R+1)+ceilZ (2*addterm Q g two 2) (R*(R+1))

private theorem price_of_layers {Q cap R : ℕ} (hQ : 0<Q) (rootPos : 0<R)
    {B : Finset ℕ} {g : Group} (cert : GroupCertificate Q cap B g 1) (room : 2*g.score≤cap)
    {initial one two : ℤ} {current prior l1 l2 : ℝ}
    (adjustment : current≤prior+alpha R*l1+beta R*l2)
    (base : prior ≤ initial) (first : l1≤coeff B 1*one) (second : l2≤coeff B 2*two) :
    current ≤ (price Q R g initial one two:ℝ) := by
  have α : 0≤alpha R := by unfold alpha; positivity
  have β : 0≤beta R := by unfold beta; positivity
  have firstBound := first.trans (enclosure cert hQ (by omega : 1*g.score≤cap) one)
  have secondBound := second.trans (enclosure cert hQ room two)
  have r1 : 0<R+1 := by omega
  have r2 : 0<R*(R+1) := Nat.mul_pos rootPos r1
  have first_round : alpha R*(addterm Q g one 1:ℝ) ≤ (ceilZ (2*addterm Q g one 1) (R+1):ℝ) := by
    have rounded := ceilZ_bound (2*addterm Q g one 1) r1
    push_cast at rounded
    convert rounded using 1
    unfold alpha
    ring
  have second_round : beta R*(addterm Q g two 2:ℝ) ≤ (ceilZ (2*addterm Q g two 2) (R*(R+1)):ℝ) := by
    have rounded := ceilZ_bound (2*addterm Q g two 2) r2
    push_cast at rounded
    convert rounded using 1
    unfold beta
    ring
  unfold price
  push_cast
  exact adjustment.trans (add_le_add (add_le_add base
    ((mul_le_mul_of_nonneg_left firstBound α).trans first_round))
    ((mul_le_mul_of_nonneg_left secondBound β).trans second_round))

private theorem signed_price {Q cap R n A d : ℕ} {B : Finset ℕ} {g : Group}
    (hQ : 0<Q) (rootPos : 0<R) (room : 2*g.score≤cap) (cert : GroupCertificate Q cap B g 1)
    {updated f₀ f₁ f₂ : ℕ→ℝ} {initial one two : ℤ}
    (unscaled : multiples (halfInterval n A) d updated ≤ multiples (halfInterval n A) d f₀-
      alpha R*layer (halfInterval n A) d B 1 f₁+beta R*layer (halfInterval n A) d B 2 f₂)
    (old : signed Q n A d f₀ true ≤ initial)
    (layerOne : ∀ U∈B.powersetCard 1,signed Q n A (d*divisor U) f₁ false ≤ one)
    (layerTwo : ∀ U∈B.powersetCard 2,signed Q n A (d*divisor U) f₂ true ≤ two) :
    signed Q n A d updated true ≤ (price Q R g initial one two:ℝ) := by
  let C := (Q:ℝ)*((d:ℝ)/width n)
  let support := halfInterval n A
  have first := signed_layer_cost B cert.primes f₁ false one layerOne
  have second := signed_layer_cost B cert.primes f₂ true two layerTwo
  simp only [sign,Bool.false_eq_true,ite_false,neg_one_mul] at first
  simp only [sign,ite_true,one_mul] at second
  refine price_of_layers hQ rootPos cert room (l1:=C*(-layer support d B 1 f₁))
    (l2:=C*layer support d B 2 f₂) ?_ old first second
  unfold signed
  simp only [sign,ite_true,one_mul]
  change C*_ ≤ C*_+alpha R*(C*(-layer support d B 1 f₁))+beta R*(C*layer support d B 2 f₂)
  have cp : 0≤C := by dsimp [C]; positivity
  exact (mul_le_mul_of_nonneg_left unscaled cp).trans_eq (by dsimp [support]; ring)

/-- The two primes of the quadratic term are genuinely distinct, because
their addresses are indexed by a two-element subset of the current block. -/
theorem marked_word_sound {Q cap R a b M n A d : ℕ} {base P B : Finset ℕ} {g : Group}
    (hQ : 0<Q) (rootPos : 0<R) (fits : b≤a) (room : 2*g.score≤cap)
    (cert : GroupCertificate Q cap B g 1) (dis : Disjoint P B) (w : ℕ→ℝ)
    (nonnegative : ∀ p∈P,0≤w p) (mark : ∀ p∈B,w p=b) (cop : ∀ p∈B,d.Coprime p)
    (count : ∀ m∈halfInterval n A, d∣m → (hits B m).card≤M)
    {initial one two : ℤ}
    (old : signed Q n A d (jointWeight n A base P w a) true ≤ initial)
    (layerOne : ∀ U∈B.powersetCard 1,
      signed Q n A (d*divisor U) (jointWeight n A base P w (firstResidual R a b)) false ≤ one)
    (layerTwo : ∀ U∈B.powersetCard 2,
      signed Q n A (d*divisor U) (jointWeight n A base P w (secondResidual R a (firstResidual R a b) M)) true ≤ two) :
    signed Q n A d (jointWeight n A base (P∪B) w a) true ≤ (price Q R g initial one two:ℝ) :=
  signed_price hQ rootPos room cert (mass_upper dis w nonnegative rootPos fits mark cert.primes cop count)
    old layerOne layerTwo

theorem hard_word_sound {Q cap R n A d : ℕ} {P B : Finset ℕ} {g : Group}
    (hQ : 0<Q) (rootPos : 0<R) (room : 2*g.score≤cap) (cert : GroupCertificate Q cap B g 1)
    (cop : ∀ p∈B,d.Coprime p) {initial one two : ℤ}
    (old : hardMass Q n A d P ≤ initial)
    (layerOne : ∀ U∈B.powersetCard 1,signed Q n A (d*divisor U) (hardWeight n A P) false ≤ one)
    (layerTwo : ∀ U∈B.powersetCard 2,hardMass Q n A (d*divisor U) P ≤ two) :
    hardMass Q n A d (P∪B) ≤ (price Q R g initial one two:ℝ) :=
  signed_price hQ rootPos room cert (hard_mass_upper rootPos cert.primes cop) old layerOne layerTwo

#print axioms marked_word_sound
#print axioms hard_word_sound

end OppermannP2.HalfTerminalQuadratic
