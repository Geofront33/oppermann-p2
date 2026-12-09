import OppermannP2.HalfTerminalQuadraticOffers
import OppermannP2.HalfTerminalQuadraticStage
import OppermannP2.HalfTerminalQuadraticReadout
import OppermannP2.HalfTerminalQuadraticPrice
import OppermannP2.HalfTerminalQuadraticUpdate
import Mathlib.Tactic

/-! Transport one affine residual for the two correlated sieve channels. -/

namespace OppermannP2.CoupledSingleton

open Finset LegendreP2 LegendreP2.Joint
open LegendreP2.FiniteSieve (Table Group addterm legal flip sign ceilZ ceilZ_bound step)
open LegendreP2.Joint.Direct25 (term)
open LegendreP2.BlockSieve (divisor coeff)
open LegendreP2.Greaves (GroupCertificate)
open HalfTerminalQuadratic HalfJoint
open private update from LegendreP2.Joint
open HalfGreaves.Recurrence (multiples layer subset_layer hardWeight_nonneg)
open SieveMass (halfInterval)
open private oldWeight_actual newWeight_actual layer_majorant from OppermannP2.HalfTerminalQuadraticMass
open private signed_price from OppermannP2.HalfTerminalQuadraticPrice
open private enclosure from LegendreP2.DirectJointCandidates

noncomputable section

def anchor (center : ℤ) (s : ℕ) : ℤ := center-s

theorem anchor_shift (center : ℤ) (s i score rebate : ℕ) (fits : rebate ≤ score) :
    anchor center (s+i*score)+(i:ℤ)*rebate = anchor center s-(i:ℤ)*(score-rebate:ℕ) := by
  unfold anchor
  push_cast [Nat.cast_sub fits]
  ring

def transported (mark hard : Table) (s : ℕ) (drift : ℤ) (up : Bool) : ℤ :=
  mark.atSign up s + linear (if up then drift else -drift) (hard.pos s) (hard.neg s)

theorem transported_sound {Q n A d s : ℕ} {base P : Finset ℕ} (w : ℕ → ℝ)
    (up : Bool) (mark hard : Table) {center target : ℤ}
    (prior : signed Q n A d (jointWeight n A base P w (anchor center s)) up ≤ mark.atSign up s)
    (hard_pos : hardMass Q n A d (base∪P) ≤ hard.pos s)
    (hard_neg : -hardMass Q n A d (base∪P) ≤ hard.neg s) :
    signed Q n A d (jointWeight n A base P w target) up ≤
      transported mark hard s (target-anchor center s) up :=
  signed_at_translated_word w up prior hard_pos hard_neg

/-- One stored residual suffices for every child of a legal grouped
truncation. The entire transport is a known multiple of the hard mass. -/
theorem coupled_truncation {Q n A lower d s degree rebate : ℕ} {base P B : Finset ℕ} {g : Group}
    (center : ℤ) (w : ℕ→ℝ) (up : Bool) (hard mark : Table) (hQ : 0<Q)
    (fits : rebate≤g.score) (cert : GroupCertificate Q terminalHigh B g 1)
    (dis : Disjoint (base∪P) B) (prime : ∀ p∈base∪P,p.Prime)
    (old_weights : ∀ p∈P,0≤w p) (new_weights : ∀ p∈B,w p=(g.score-rebate:ℕ))
    (cell : TerminalCell lower ((base∪P)∪B) d s) (valid : legal up degree B.card)
    (room : s+degree*g.score≤terminalHigh)
    (stored : ∀ {e t}, TerminalCell lower (base∪P) e t → ∀ sign,
      signed Q n A e (jointWeight n A base P w (anchor center t)) sign ≤ mark.atSign sign t)
    (ordinary : ∀ {e t}, TerminalCell lower (base∪P) e t →
      hardMass Q n A e (base∪P) ≤ hard.pos t ∧ -hardMass Q n A e (base∪P) ≤ hard.neg t)
    (correction : ℤ) (correction0 : 0≤correction)
    (extra : degree<B.card → 0<((degree+1:ℕ):ℤ)*(g.score-rebate:ℕ)-anchor center s →
      s+(degree+1)*g.score≤terminalHigh ∧
      (((degree+1:ℕ):ℤ)*(g.score-rebate:ℕ)-anchor center s)*
        addterm Q g (hard.pos (s+(degree+1)*g.score)) (degree+1) ≤ correction) :
    let child i := transported mark hard (s+i*g.score) ((i:ℤ)*rebate) (flip up i)
    signed Q n A d (jointWeight n A base (P∪B) w (anchor center s)) up ≤
      ((∑ i∈range (degree+1),term Q g child i)+correction:ℤ) := by
  dsimp only
  apply marked_truncation_word up degree (dis.mono_left subset_union_right) w old_weights
    (anchor center s) ((g.score-rebate:ℕ):ℤ) (by positivity)
    (fun p hp => by simpa only [Int.cast_natCast] using new_weights p hp)
    cert hQ (fun p hp => cell.coprime p (mem_union_right _ hp)) valid (by omega)
    _ correction correction0
  · intro i hi U belongs
    have available : s+i*g.score≤terminalHigh :=
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _).trans room
    have child := cell.product dis prime cert belongs available
    have bounds := ordinary child
    have quote := transported_sound w (flip up i) mark hard
      (target:=anchor center (s+i*g.score)+(i:ℤ)*rebate) (stored child _) bounds.1 bounds.2
    rw [add_sub_cancel_left, anchor_shift center s i g.score rebate fits] at quote
    simpa only [Int.cast_sub, Int.cast_mul, Int.cast_natCast] using quote
  · intro positive needed
    obtain ⟨available, fixed⟩ := extra positive needed
    exact ⟨hard.pos (s+(degree+1)*g.score), by omega,
      fun _ belongs => (ordinary (cell.product dis prime cert belongs available)).1, fixed⟩

theorem linear_minorant (empty : Bool) {w a b r : ℝ} {k : ℕ} (w0 : 0≤w)
    (r0 : 0≤r) (one : a-b≤r) (more : a≤2*r) :
    oldWeight empty w a-(k:ℝ)*oldWeight empty w r ≤ newWeight empty w a b k := by
  by_cases k0 : k=0
  · simp [k0, newWeight]
  by_cases k1 : k=1
  · subst k
    cases empty <;> simp [oldWeight, newWeight]
    linarith
  have two : (2:ℝ)≤k := by exact_mod_cast (show 2≤k by omega)
  cases empty
  · simp [oldWeight, newWeight, k0, k1]
    nlinarith only [mul_nonneg (show 0≤(k:ℝ)-1 by linarith) w0]
  · simp [oldWeight, newWeight, k0, k1]
    exact more.trans (mul_le_mul_of_nonneg_right two r0)

theorem actual_linear_minorant {P B : Finset ℕ} (dis : Disjoint P B) (w : ℕ→ℝ) (m : ℕ)
    (nonnegative : ∀ p∈P,0≤w p) {a b r : ℝ} (mark : ∀ p∈B,w p=b)
    (r0 : 0≤r) (one : a-b≤r) (more : a≤2*r) :
    actual P w m a - ((hits B m).card:ℝ)*actual P w m r ≤ actual (P∪B) w m a := by
  have old_nonnegative : 0 ≤ singleWeight (hits P m) w := by
    unfold singleWeight
    split
    · exact sum_nonneg fun p hp => nonnegative p (mem_filter.mp hp).1
    · exact le_rfl
  have bound := linear_minorant (decide ((hits P m).card=0))
    (k:=(hits B m).card) old_nonnegative r0 one more
  rw [update dis m w a b mark]
  simpa only [oldWeight_actual, newWeight_actual] using bound

theorem quadratic_residual_nonpositive {a b r : ℝ} (b0 : 0≤b) (small : a≤b) (r0 : 0≤r) :
    ∀ k : ℕ, 2≤k → (k:ℝ)*(a-b)-a ≤ (k.choose 2:ℝ)*r := by
  intro k hk
  have two : (2:ℝ) ≤ k := by exact_mod_cast hk
  have bound := mul_le_mul_of_nonpos_right two (sub_nonpos.mpr small)
  have nonnegative : 0 ≤ (k.choose 2:ℝ)*r := by positivity
  linarith only [nonnegative, bound, small, b0]

/-- The degree-two correction need only check the integer turning point
of the ratio, with no bound on the number of hits in the group. -/
theorem quadratic_residual_at_peak {a b r : ℝ} (f : ℕ) (positive : b<a)
    (low : (a-b)*f ≤ 2*a) (high : 2*a ≤ (a-b)*((f:ℝ)+1))
    (at_peak : ((max 2 f:ℕ):ℝ)*(a-b)-a ≤ ((max 2 f).choose 2:ℝ)*r) :
    ∀ k : ℕ, 2≤k → (k:ℝ)*(a-b)-a ≤ (k.choose 2:ℝ)*r := by
  intro k two
  let j := max 2 f
  have j2 : 2≤j := le_max_left _ _
  have pos (l : ℕ) (l2 : 2≤l) : (0:ℝ)<l*((l:ℝ)-1) := by
    have l2r : (2:ℝ)≤l := by exact_mod_cast l2
    exact mul_pos (by linarith) (by linarith)
  have pivot := quotient_le_at_clamp (x:=a-b) (a:=a) (F:=f) (M:=max k j)
    (sub_nonneg.mpr positive.le) low high two (le_max_left _ _)
  rw [show min (max k j) (max 2 f)=j from min_eq_right (le_max_right _ _)] at pivot
  have jbound : quotient (a-b) a j ≤ r/2 := by
    apply (div_le_iff₀ (pos j j2)).mpr
    change (j:ℝ)*(a-b)-a ≤ (j.choose 2:ℝ)*r at at_peak
    rw [Nat.cast_choose_two] at at_peak
    convert at_peak using 1 <;> ring
  have bound := (div_le_iff₀ (pos k two)).mp (pivot.trans jbound)
  rw [Nat.cast_choose_two]
  convert bound using 1 <;> ring

def affineCorrection (a b : ℝ) : ℝ := max 0 (max ((a-b)/3) (max ((2*a-3*b)/3) (a-2*b)))

/-- Integer roots at 3 and 4, and at 2 and 3, give the two internal
chord estimates. The four affine branches use constant denominators. -/
theorem affineCorrection_sound {a b : ℝ} (b0 : 0≤b) (k : ℕ) (two : 2≤k) :
    (k:ℝ)*(a-b)-a ≤ (k.choose 2:ℝ)*affineCorrection a b := by
  let c : ℝ := k.choose 2
  have c0 : 0≤c := by dsimp [c]; positivity
  have c_formula : c=(k:ℝ)*((k:ℝ)-1)/2 := by simp only [c,Nat.cast_choose_two]
  have k2 : (2:ℝ)≤k := by exact_mod_cast two
  have adjacent34 : 0≤((k:ℝ)-3)*((k:ℝ)-4) := by
    by_cases small : k≤3
    · have h : (k:ℝ)≤3 := by exact_mod_cast small
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · have h : (4:ℝ)≤k := by exact_mod_cast (show 4≤k by omega)
      exact mul_nonneg (by linarith) (by linarith)
  have adjacent23 : 0≤((k:ℝ)-2)*((k:ℝ)-3) := by
    by_cases small : k=2
    · simp [small]
    · have h : (3:ℝ)≤k := by exact_mod_cast (show 3≤k by omega)
      exact mul_nonneg (by linarith) (by linarith)
  have one : (k:ℝ)-2≤c/3 := by nlinarith only [c_formula, adjacent34]
  have next : 2*(k:ℝ)-3≤c := by nlinarith only [c_formula, adjacent23]
  have slope : (k:ℝ)-1≤c := by linarith only [next,k2]
  change _ ≤ c*affineCorrection a b
  have finish {t : ℝ} (pick : t≤affineCorrection a b) (point : (k:ℝ)*(a-b)-a≤c*t) :
      (k:ℝ)*(a-b)-a≤c*affineCorrection a b :=
    point.trans (mul_le_mul_of_nonneg_left pick c0)
  by_cases left : a≤b
  · exact quadratic_residual_nonpositive b0 left (le_max_left _ _) k two
  by_cases first : a≤2*b
  · apply finish ((le_max_left _ _).trans (le_max_right _ _) : (a-b)/3≤affineCorrection a b)
    have line := mul_le_mul_of_nonneg_right one (by linarith : 0≤a-b)
    nlinarith only [line, first]
  by_cases last : a≤3*b
  · apply finish (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _) :
      (2*a-3*b)/3≤affineCorrection a b)
    have l := mul_le_mul_of_nonneg_right one (by linarith : 0≤3*b-a)
    have h := mul_le_mul_of_nonneg_right next (by linarith : 0≤a-2*b)
    nlinarith only [l,h]
  · apply finish (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _) :
      a-2*b≤affineCorrection a b)
    have l := mul_le_mul_of_nonneg_right next b0
    have h := mul_le_mul_of_nonneg_right slope (by linarith : 0≤a-3*b)
    nlinarith only [l,h]

theorem actual_quadratic_majorant {P B : Finset ℕ} (dis : Disjoint P B) (w : ℕ→ℝ) (m : ℕ)
    (nonnegative : ∀ p∈P,0≤w p) {a b r : ℝ} (mark : ∀ p∈B,w p=b)
    (two : ∀ k : ℕ, 2≤k → (k:ℝ)*(a-b)-a ≤ (k.choose 2:ℝ)*r) :
    actual (P∪B) w m a ≤ actual P w m a - ((hits B m).card:ℝ)*actual P w m (a-b) +
      (((hits B m).card.choose 2:ℕ):ℝ)*actual P w m r := by
  have old_nonnegative : 0 ≤ singleWeight (hits P m) w := by
    unfold singleWeight
    split
    · exact sum_nonneg fun p hp => nonnegative p (mem_filter.mp hp).1
    · exact le_rfl
  have a1 : alpha 1=1 := by norm_num [alpha]
  have b1 : beta 1=1 := by norm_num [beta]
  have bound := marked_upper (R:=1) (M:=(hits B m).card) (k:=(hits B m).card)
    (by decide) le_rfl (decide ((hits P m).card=0)) (residual:=a) (fresh:=b) (first:=a-b) (second:=r)
    old_nonnegative (by simp [a1]) (by intro j hj _; simpa only [a1,b1,one_mul] using two j hj)
  rw [update dis m w a b mark]
  simpa only [oldWeight_actual,newWeight_actual,a1,b1,one_mul] using bound

/-- The lower, first-order candidate uses a single product-modulus layer. -/
theorem signed_linear_minorant {Q n A d top : ℕ} {base P B : Finset ℕ} {g : Group}
    (w : ℕ→ℝ) (dis : Disjoint P B) (nonnegative : ∀ p∈P,0≤w p)
    {a b r : ℝ} (mark : ∀ p∈B,w p=b) (r0 : 0≤r) (one : a-b≤r) (more : a≤2*r)
    (cert : GroupCertificate Q top B g 1) (hQ : 0<Q) (room : g.score≤top)
    (cop : ∀ p∈B,d.Coprime p) {init child : ℤ}
    (old : signed Q n A d (jointWeight n A base P w a) false ≤ init)
    (next : ∀ U∈B.powersetCard 1,
      signed Q n A (d*divisor U) (jointWeight n A base P w r) true ≤ child) :
    signed Q n A d (jointWeight n A base (P∪B) w a) false ≤ (init+addterm Q g child 1:ℤ) := by
  classical
  let support := halfInterval n A
  let prior := jointWeight n A base P w a
  let updated := jointWeight n A base (P∪B) w a
  let first := jointWeight n A base P w r
  have raw : multiples support d prior ≤ multiples support d updated+layer support d B 1 first := by
    unfold layer
    rw [←subset_layer support d 1 B first cop]
    unfold multiples
    rw [←sum_add_distrib]
    apply sum_le_sum
    intro m _
    by_cases divides : d∣m
    · simp only [ite_eq_left divides, primeSubsetCount_eq_choose B m _ cert.primes, Nat.choose_one_right]
      have point := (sub_le_iff_le_add.mp (actual_linear_minorant dis w m nonnegative mark r0 one more))
      have weighted := mul_le_mul_of_nonneg_left point (hardWeight_nonneg n A base m)
      dsimp [prior, updated, first, jointWeight]
      unfold hits at weighted
      convert weighted using 1
      ring
    · simp [divides]
  let C := (Q:ℝ)*(d/width n)
  have c0 : 0≤C := by dsimp [C]; positivity
  have priorPrice : C*(-multiples support d prior) ≤ init := by
    simpa [signed, sign, C, support, prior] using old
  have firstPrice := (signed_layer_cost B cert.primes first true child next).trans
    (enclosure cert hQ (by simpa only [Nat.one_mul] using room) child)
  simp only [sign, ite_true, one_mul] at firstPrice
  have charge : C*(-multiples support d updated) ≤ C*(-multiples support d prior)+
      C*layer support d B 1 first := by
    linarith only [mul_le_mul_of_nonneg_left raw c0]
  simpa [signed, sign, C, support, updated, Int.cast_add] using
    charge.trans (add_le_add priorPrice firstPrice)

theorem signed_quadratic_majorant {Q n A d top : ℕ} {base P B : Finset ℕ} {g : Group}
    (w : ℕ→ℝ) (dis : Disjoint P B) (nonnegative : ∀ p∈P,0≤w p)
    {a b r : ℝ} (mark : ∀ p∈B,w p=b)
    (two : ∀ k : ℕ, 2≤k → (k:ℝ)*(a-b)-a ≤ (k.choose 2:ℝ)*r)
    (cert : GroupCertificate Q top B g 1) (hQ : 0<Q) (room : 2*g.score≤top)
    (cop : ∀ p∈B,d.Coprime p) {init first second : ℤ}
    (old : signed Q n A d (jointWeight n A base P w a) true ≤ init)
    (one : ∀ U∈B.powersetCard 1,
      signed Q n A (d*divisor U) (jointWeight n A base P w (a-b)) false ≤ first)
    (next : ∀ U∈B.powersetCard 2,
      signed Q n A (d*divisor U) (jointWeight n A base P w r) true ≤ second) :
    signed Q n A d (jointWeight n A base (P∪B) w a) true ≤ (price Q 1 g init first second:ℤ) := by
  apply signed_price hQ (by decide : 0<1) room cert _ old one next
  apply layer_majorant cop
  intro m _ _
  have weighted := mul_le_mul_of_nonneg_left (actual_quadratic_majorant dis w m nonnegative mark two)
    (hardWeight_nonneg n A base m)
  rw [primeSubsetCount_eq_choose B m _ cert.primes, primeSubsetCount_eq_choose B m _ cert.primes,
    Nat.choose_one_right]
  simp only [jointWeight, alpha, beta] at ⊢
  unfold hits at weighted
  convert weighted using 1
  ring

def affineWord (a b : ℤ) : ℤ := max 0 (max (ceilZ (a-b) 3) (max (ceilZ (2*a-3*b) 3) (a-2*b)))

theorem affineWord_sound (a b : ℤ) : affineCorrection a b ≤ affineWord a b := by
  have one := ceilZ_bound (a-b) (by decide : 0<3)
  have two := ceilZ_bound (2*a-3*b) (by decide : 0<3)
  push_cast at one two
  unfold affineCorrection affineWord
  push_cast
  exact max_le_max le_rfl (max_le_max one (max_le_max two le_rfl))

def lowerWord (a b : ℤ) : ℤ := max 0 (max (a-b) (ceilZ a 2))

theorem lowerWord_sound (a b : ℤ) :
    (0:ℝ)≤lowerWord a b ∧ (a:ℝ)-b≤lowerWord a b ∧ (a:ℝ)≤2*(lowerWord a b:ℝ) := by
  have half := ceilZ_bound a (by decide : 0<2)
  unfold lowerWord
  push_cast
  refine ⟨le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _), ?_⟩
  have h : (a:ℝ)/2 ≤ max 0 (max ((a:ℝ)-b) (ceilZ a 2:ℝ)) :=
    half.trans ((le_max_right _ _).trans (le_max_right _ _))
  linarith only [h]

/-- At the reference addresses of an actual row, the lower offer needs
one child address and never reads the correction layer beyond it. -/
theorem terminal_coupled_linear {Q n A lower d s : ℕ} {base P B : Finset ℕ} {g : Group}
    (center b : ℤ) (w : ℕ→ℝ) (hQ : 0<Q) (cert : GroupCertificate Q terminalHigh B g 1)
    (dis : Disjoint (base∪P) B) (primes : ∀ p∈base∪P,p.Prime)
    (old_weights : ∀ p∈P,0≤w p) (new_weights : ∀ p∈B,w p=b)
    (cell : TerminalCell lower ((base∪P)∪B) d s) (room : s+g.score≤terminalHigh)
    (read : Bool→ℕ→ℤ→ℤ)
    (stored : ∀ {e t}, TerminalCell lower (base∪P) e t → ∀ sign (r : ℤ),
      signed Q n A e (jointWeight n A base P w r) sign ≤ read sign t r) :
    let a := anchor center s
    signed Q n A d (jointWeight n A base (P∪B) w a) false ≤
      (read false s a + addterm Q g (read true (s+g.score) (lowerWord a b)) 1 : ℤ) := by
  dsimp only
  have ⟨r0,one,more⟩ := lowerWord_sound (anchor center s) b
  apply signed_linear_minorant w (dis.mono_left subset_union_right) old_weights new_weights
    r0 one more cert hQ (by omega) (fun p hp => cell.coprime p (mem_union_right _ hp))
    (stored cell.previous false _)
  intro U subset
  have child := cell.product dis primes cert subset (by simpa only [Nat.one_mul] using room)
  simpa only [Nat.one_mul] using stored child true _

/-- The upper offer uses two child addresses and the affine correction,
without a hit-count cap or a third child address. -/
theorem terminal_coupled_quadratic {Q n A lower d s : ℕ} {base P B : Finset ℕ} {g : Group}
    (center b : ℤ) (b0 : 0≤b) (w : ℕ→ℝ) (hQ : 0<Q)
    (cert : GroupCertificate Q terminalHigh B g 1)
    (dis : Disjoint (base∪P) B) (primes : ∀ p∈base∪P,p.Prime)
    (old_weights : ∀ p∈P,0≤w p) (new_weights : ∀ p∈B,w p=b)
    (cell : TerminalCell lower ((base∪P)∪B) d s) (room : s+2*g.score≤terminalHigh)
    (read : Bool→ℕ→ℤ→ℤ)
    (stored : ∀ {e t}, TerminalCell lower (base∪P) e t → ∀ sign (r : ℤ),
      signed Q n A e (jointWeight n A base P w r) sign ≤ read sign t r) :
    let a := anchor center s
    signed Q n A d (jointWeight n A base (P∪B) w a) true ≤
      (price Q 1 g (read true s a) (read false (s+g.score) (a-b))
        (read true (s+2*g.score) (affineWord a b)) : ℤ) := by
  dsimp only
  have two (k : ℕ) (hk : 2≤k) :
      (k:ℝ)*((anchor center s:ℝ)-b)-anchor center s ≤
        (k.choose 2:ℝ)*(affineWord (anchor center s) b:ℝ) :=
    (affineCorrection_sound (by exact_mod_cast b0) k hk).trans
      (mul_le_mul_of_nonneg_left (affineWord_sound (anchor center s) b) (by positivity))
  apply signed_quadratic_majorant w (dis.mono_left subset_union_right) old_weights new_weights
    two cert hQ (by omega) (fun p hp => cell.coprime p (mem_union_right _ hp)) (stored cell.previous true _)
  · intro U subset
    have child := cell.product dis primes cert subset (by omega : s+1*g.score≤terminalHigh)
    simpa only [Nat.one_mul, Int.cast_sub] using stored child false (anchor center s-b)
  · intro U subset
    exact stored (cell.product dis primes cert subset room) true _

/-- The marked update at an address consists of a fallback and the one
admissible linear or quadratic offer. -/
def twoLayerWord (Q s : ℕ) (center b : ℤ) (g : Group) (up : Bool)
    (fallback : ℤ) (read : Bool→ℕ→ℤ→ℤ) : ℤ :=
  let a := anchor center s
  if up then
    if 2≤g.size ∧ s+2*g.score≤terminalHigh then
      min fallback (price Q 1 g (read true s a) (read false (s+g.score) (a-b))
        (read true (s+2*g.score) (affineWord a b)))
    else fallback
  else
    if 1≤g.size ∧ s+g.score≤terminalHigh then
      min fallback (read false s a + addterm Q g (read true (s+g.score) (lowerWord a b)) 1)
    else fallback

theorem twoLayerWord_sound {Q n A lower d s : ℕ} {base P B : Finset ℕ} {g : Group}
    (center b : ℤ) (b0 : 0≤b) (w : ℕ→ℝ) (hQ : 0<Q)
    (cert : GroupCertificate Q terminalHigh B g 1) (dis : Disjoint (base∪P) B)
    (primes : ∀ p∈base∪P,p.Prime) (old_weights : ∀ p∈P,0≤w p) (new_weights : ∀ p∈B,w p=b)
    (cell : TerminalCell lower ((base∪P)∪B) d s) (up : Bool) (fallback : ℤ)
    (read : Bool→ℕ→ℤ→ℤ)
    (stored : ∀ {e t}, TerminalCell lower (base∪P) e t → ∀ sign (r : ℤ),
      signed Q n A e (jointWeight n A base P w r) sign ≤ read sign t r)
    (basic : signed Q n A d (jointWeight n A base (P∪B) w (anchor center s)) up ≤ fallback) :
    signed Q n A d (jointWeight n A base (P∪B) w (anchor center s)) up ≤
      twoLayerWord Q s center b g up fallback read := by
  cases up
  · simp only [twoLayerWord, Bool.false_eq_true, ite_false]
    split
    · rename_i visible
      rw [Int.cast_min]
      exact le_min basic (terminal_coupled_linear center b w hQ cert dis primes
        old_weights new_weights cell visible.2 read stored)
    · exact basic
  · simp only [twoLayerWord, ite_true]
    split
    · rename_i visible
      rw [Int.cast_min]
      exact le_min basic (terminal_coupled_quadratic center b b0 w hQ cert dis primes
        old_weights new_weights cell visible.2 read stored)
    · exact basic

private theorem current_cap_le_previous {P B : Finset ℕ} (dis : Disjoint P B) (m : ℕ)
    (w : ℕ→ℝ) (old : ∀ p∈P,0≤w p) {b : ℝ} (b0 : 0≤b) (mark : ∀ p∈B,w p=b) :
    actual (P∪B) w m b ≤ actual P w m b := by
  have w0 : 0 ≤ singleWeight (hits P m) w := by
    unfold singleWeight
    split
    · exact sum_nonneg fun p hp => old p (mem_filter.mp hp).1
    · exact le_rfl
  let k := (hits B m).card
  rw [update dis m w b b mark, ←newWeight_actual, ←oldWeight_actual]
  change newWeight _ _ b b k ≤ oldWeight _ _ b
  by_cases k0 : k=0
  · simp [newWeight,k0]
  · by_cases k1 : k=1 <;> by_cases p0 : (hits P m).card=0 <;>
      simp [newWeight,oldWeight,k0,k1,p0,b0,w0]

theorem capCarry {Q n A d : ℕ} {base P B : Finset ℕ} (w : ℕ→ℝ) (dis : Disjoint P B)
    (weights : ∀ p∈P,0≤w p) {before b price upper : ℤ} (b0 : 0≤b) (increased : before≤b)
    (mark : ∀ p∈B,w p=b)
    (old : signed Q n A d (jointWeight n A base P w before) true ≤ price)
    (hard : hardMass Q n A d (base∪P) ≤ upper) :
    signed Q n A d (jointWeight n A base (P∪B) w b) true ≤
      (price+(b-before)*upper:ℤ) := by
  have mono : signed Q n A d (jointWeight n A base (P∪B) w b) true ≤
      signed Q n A d (jointWeight n A base P w b) true := by
    unfold signed multiples
    simp only [sign, ite_true, one_mul]
    apply mul_le_mul_of_nonneg_left _ (by unfold width; positivity)
    apply sum_le_sum
    intro m _
    by_cases divides : d∣m
    · simp only [ite_eq_left divides, jointWeight]
      exact mul_le_mul_of_nonneg_left (current_cap_le_previous dis m w weights (by exact_mod_cast b0) mark)
        (hardWeight_nonneg n A base m)
    · simp [divides]
  have drift : (0:ℝ)≤(b:ℝ)-before := sub_nonneg.mpr (by exact_mod_cast increased)
  have moved := signed_translate Q n A d base P w (before:ℝ) ((b:ℝ)-before) true
  rw [show (before:ℝ)+((b:ℝ)-before)=b by ring] at moved
  simp only [sign, ite_true, one_mul] at moved
  push_cast
  exact mono.trans (moved.le.trans (add_le_add old (mul_le_mul_of_nonneg_left hard drift)))

theorem laterAddress {lower d s t : ℕ} {P : Finset ℕ} (cell : TerminalCell lower P d s)
    (later : s≤t) (inside : t≤terminalHigh) : TerminalCell lower P d t :=
  ⟨cell.modulus_pos, inside, cell.starts.trans later,
    cell.score.trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_right later _)), cell.coprime⟩

/-- Rounding only the marked address upwards preserves its physical
modulus. The hard read can stay at the original address. -/
theorem rounded_mark_read {Q n A lower d s t : ℕ} {base P : Finset ℕ} {w : ℕ→ℝ}
    (center target : ℤ) (up : Bool) (hard mark : Table)
    (cell : TerminalCell lower (base∪P) d s) (later : s≤t) (inside : t≤terminalHigh)
    (stored : TerminalCell lower (base∪P) d t →
      signed Q n A d (jointWeight n A base P w (anchor center t)) up ≤ mark.atSign up t)
    (positive : hardMass Q n A d (base∪P) ≤ hard.pos s)
    (negative : -hardMass Q n A d (base∪P) ≤ hard.neg s) :
    signed Q n A d (jointWeight n A base P w target) up ≤
      (mark.atSign up t + linear (if up then target-anchor center t else -(target-anchor center t))
        (hard.pos s) (hard.neg s) : ℤ) :=
  signed_at_translated_word w up (stored (laterAddress cell later inside)) positive negative

structure Frame where
  hard : Table
  mark : Table
  atCap : ℕ → ℤ

def Frame.Sound (f : Frame) (kept : ℕ→Prop) (Q n A lower : ℕ) (center cap : ℤ)
    (base P : Finset ℕ) (w : ℕ→ℝ) : Prop :=
  ∀ {d s}, TerminalCell lower (base∪P) d s →
    (hardMass Q n A d (base∪P) ≤ f.hard.pos s ∧ -hardMass Q n A d (base∪P) ≤ f.hard.neg s) ∧
    signed Q n A d (jointWeight n A base P w cap) true ≤ f.atCap s ∧
      ∀ up, kept s → signed Q n A d (jointWeight n A base P w (anchor center s)) up ≤ f.mark.atSign up s

def Frame.fallback (f : Frame) (cap : ℤ) (up : Bool) (s : ℕ) (target : ℤ) : ℤ :=
  if up then f.atCap s + linear (target-cap) (f.hard.pos s) (f.hard.neg s)
  else linear (-target) (f.hard.pos s) (f.hard.neg s)

theorem cap_fallback_sound {Q n A d : ℕ} {base P : Finset ℕ} {w : ℕ→ℝ} {cap target Hup Hneg Aup : ℤ}
    (input : signed Q n A d (jointWeight n A base P w cap) true ≤ Aup)
    (positive : hardMass Q n A d (base∪P) ≤ Hup)
    (negative : -hardMass Q n A d (base∪P) ≤ Hneg) :
    signed Q n A d (jointWeight n A base P w target) true ≤
      (Aup+linear (target-cap) Hup Hneg:ℤ) :=
  signed_at_translated_word w true input positive negative

theorem negative_fallback_sound {Q n A d : ℕ} {base P : Finset ℕ} {w : ℕ→ℝ}
    {cap target Hup Hneg : ℤ} (cap0 : 0≤cap) (weights : ∀ p∈P,0≤w p ∧ w p≤cap)
    (positive : hardMass Q n A d (base∪P) ≤ Hup)
    (negative : -hardMass Q n A d (base∪P) ≤ Hneg) :
    signed Q n A d (jointWeight n A base P w target) false ≤ (linear (-target) Hup Hneg:ℤ) := by
  have cap0r : (0:ℝ)≤cap := by exact_mod_cast cap0
  have raw := (signed_fallback (b:=cap) cap0r (base:=base) Q n A d w weights target).2
  rw [signed_eq_hard]
  simp only [sign, Bool.false_eq_true, ite_false, neg_one_mul]
  have bound := linear_ge (c:=-target) positive negative
  rw [Int.cast_neg] at bound
  exact raw.trans bound

def Frame.read (f : Frame) (round : ℕ→ℕ) (center cap : ℤ) (up : Bool) (s : ℕ) (target : ℤ) : ℤ :=
  let drift := target-anchor center (round s)
  min (f.mark.atSign up (round s)+linear (if up then drift else -drift) (f.hard.pos s) (f.hard.neg s))
    (f.fallback cap up s target)

theorem Frame.read_sound {Q n A lower d s : ℕ} {base P : Finset ℕ} {w : ℕ→ℝ} {f : Frame}
    {center cap : ℤ} {kept : ℕ→Prop} {round : ℕ→ℕ}
    (valid : ∀ s ≤ terminalHigh, s≤round s ∧ round s≤terminalHigh ∧ kept (round s))
    (cap0 : 0≤cap) (weights : ∀ p∈P,0≤w p ∧ w p≤cap)
    (known : f.Sound kept Q n A lower center cap base P w) (cell : TerminalCell lower (base∪P) d s)
    (up : Bool) (target : ℤ) :
    signed Q n A d (jointWeight n A base P w target) up ≤ f.read round center cap up s target := by
  obtain ⟨⟨pos, neg⟩, atCap, _⟩ := known cell
  obtain ⟨later, fits, present⟩ := valid s cell.live
  rw [Frame.read, Int.cast_min]
  apply le_min (rounded_mark_read center target up f.hard f.mark cell later fits
    (fun c => (known c).2.2 up present) pos neg)
  cases up
  · exact negative_fallback_sound cap0 weights pos neg
  · exact cap_fallback_sound atCap pos neg

def Frame.advance (f : Frame) (round : ℕ→ℕ) (Q : ℕ) (center prev b : ℤ) (g : Group) : Frame :=
  let nextHard := step Q terminalHigh g f.hard
  let nextCap (s : ℕ) := f.atCap s+(b-prev)*f.hard.pos s
  let upper (s : ℕ) := twoLayerWord Q s center b g true
    (nextCap s+linear (anchor center s-b) (nextHard.pos s) (nextHard.neg s)) (f.read round center prev)
  let negative (s : ℕ) := twoLayerWord Q s center b g false
    (linear (-anchor center s) (nextHard.pos s) (nextHard.neg s)) (f.read round center prev)
  ⟨nextHard, ⟨upper, negative⟩, nextCap⟩

theorem Frame.advance_sound {Q n A lower : ℕ} {base P B : Finset ℕ} {g : Group} {w : ℕ→ℝ}
    {f : Frame} {center prev b : ℤ} {kept : ℕ→Prop} {round : ℕ→ℕ}
    (valid : ∀ s ≤ terminalHigh, s≤round s ∧ round s≤terminalHigh ∧ kept (round s))
    (hQ : 0<Q) (prev0 : 0≤prev) (cap_step : prev≤b)
    (cert : GroupCertificate Q terminalHigh B g 1)
    (dis : Disjoint (base∪P) B) (primes : ∀ p∈base∪P,p.Prime)
    (old_weights : ∀ p∈P,0≤w p ∧ w p≤prev) (mark : ∀ p∈B,w p=b)
    (past : f.Sound kept Q n A lower center prev base P w) :
    (f.advance round Q center prev b g).Sound kept Q n A lower center b base (P∪B) w := by
  intro d s cell
  have outer : TerminalCell lower ((base∪P)∪B) d s := by
    simpa only [union_assoc] using cell
  have h := terminal_hard_step_sound hQ cert dis primes outer f.hard (fun c => (past c).1)
  have hp : hardMass Q n A d (base∪(P∪B)) ≤ (step Q terminalHigh g f.hard).pos s := by
    simpa only [union_assoc] using h.1
  have hn : -hardMass Q n A d (base∪(P∪B)) ≤ (step Q terminalHigh g f.hard).neg s := by
    simpa only [union_assoc] using h.2
  have b0 := prev0.trans cap_step
  have br : (prev:ℝ)≤b := by exact_mod_cast cap_step
  have old_pos (p : ℕ) (member : p∈P) := (old_weights p member).1
  have both_weights (p : ℕ) (member : p∈P∪B) : 0≤w p ∧ w p≤b := by
    rcases mem_union.mp member with before | fresh
    · exact ⟨old_pos p before, (old_weights p before).2.trans br⟩
    · rw [mark p fresh]
      exact ⟨by exact_mod_cast b0, le_rfl⟩
  have cap := capCarry w (dis.mono_left subset_union_right) old_pos b0 cap_step mark
    (past outer.previous).2.1 (past outer.previous).1.1
  refine ⟨⟨hp,hn⟩,cap,?_⟩
  intro up _
  have read {e t} (input : TerminalCell lower (base∪P) e t) (u : Bool) (r : ℤ) :=
    Frame.read_sound valid prev0 old_weights past input u r
  cases up
  · simpa only [Frame.advance, Table.atSign, Bool.false_eq_true, ite_false] using
      twoLayerWord_sound center b b0 w hQ cert dis primes old_pos mark outer false
        _ (f.read round center prev) read (negative_fallback_sound b0 both_weights hp hn)
  · simpa only [Frame.advance, Table.atSign, ite_true] using
      twoLayerWord_sound center b b0 w hQ cert dis primes old_pos mark outer true
        _ (f.read round center prev) read (cap_fallback_sound cap hp hn)

def Frame.seed (hard : Table) (center : ℤ) : Frame :=
  ⟨hard, ⟨fun s => linear (anchor center s) (hard.pos s) (hard.neg s),
         fun s => linear (-anchor center s) (hard.pos s) (hard.neg s)⟩, fun _ => 0⟩

theorem Frame.seed_sound {Q n A lower : ℕ} {base : Finset ℕ} {w : ℕ→ℝ}
    (hard : Table) (center : ℤ) (kept : ℕ→Prop)
    (sound : ∀ {d s}, TerminalCell lower base d s →
      hardMass Q n A d base ≤ hard.pos s ∧ -hardMass Q n A d base ≤ hard.neg s) :
    (Frame.seed hard center).Sound kept Q n A lower center 0 base ∅ w := by
  intro d s cell
  have ⟨pos,neg⟩ := sound (by simpa using cell : TerminalCell lower base d s)
  refine ⟨by simpa [Frame.seed] using And.intro pos neg, ?_, ?_⟩
  · simp [Frame.seed, signed_empty]
  · intro up _
    rw [signed_eq_hard, signed_empty]
    cases up
    · simpa only [Frame.seed, Table.atSign, sign, Bool.false_eq_true, ite_false,
        neg_one_mul, one_mul, Int.cast_neg, neg_mul] using (linear_ge (c:=-anchor center s) pos neg)
    · simpa only [Frame.seed, Table.atSign, sign, ite_true, one_mul] using
        (linear_ge (c:=anchor center s) pos neg)

def kept32 (s : ℕ) : Prop := s % 32=0 ∨ s=terminalHigh

def round32 (s : ℕ) : ℕ := min terminalHigh (32*((s+31)/32))

theorem round32_valid (s : ℕ) (live : s≤terminalHigh) :
    s≤round32 s ∧ round32 s≤terminalHigh ∧ kept32 (round32 s) := by
  unfold round32 kept32
  by_cases inside : 32*((s+31)/32)≤terminalHigh
  · rw [min_eq_right inside]
    refine ⟨by omega, inside, Or.inl ?_⟩
    omega
  · rw [min_eq_left (le_of_not_ge inside)]
    exact ⟨live, le_rfl, Or.inr rfl⟩

#print axioms coupled_truncation
#print axioms actual_linear_minorant
#print axioms quadratic_residual_at_peak
#print axioms affineCorrection_sound
#print axioms signed_linear_minorant
#print axioms signed_quadratic_majorant
#print axioms terminal_coupled_linear
#print axioms terminal_coupled_quadratic
#print axioms twoLayerWord_sound
#print axioms capCarry
#print axioms rounded_mark_read
#print axioms Frame.read_sound
#print axioms Frame.advance_sound
#print axioms Frame.seed_sound
#print axioms round32_valid

end
end OppermannP2.CoupledSingleton
