import ImprovedFoldFourier
import ShiftedIdentityTensor

/-! The half-diagonal fold price, with the energy parameter preserved
through both Fourier cutoffs and the Möbius quotient. -/
namespace OppermannP2.ShiftedFoldTensor

open Finset Real LegendreP2.Comparison
open TentTailCount (reference logReference)
open ScoreSieveCoprime
open ScoreSieveOddTent (discrepancy)
open ImprovedFoldFourier (uniformPrice smallPrice)
open ScoreSieveFrequencyBoxExperiment (diagonal inverse positive)

noncomputable section

theorem bounded_discrepancy {winLength center fold M N : ℕ} {X E rho : ℝ}
    (widthTwo : 2 ≤ winLength) (fp : 0 < fold) (mp : 0 < M) (np : 0 < N) (xp : 0 < X)
    (I J : Finset ℕ) (long : I ⊆ Ico M (2*M))
    (short : ∀ n ∈ J, N ≤ n ∧ n < 2*N ∧ Odd n)
    (recip : (∑ m ∈ I, 1/(m:ℝ)^2) ≤ E) (density : (J.card:ℝ) ≤ rho*N) (rho0 : 0 ≤ rho)
    (fits : ∀ m ∈ I, ∀ n ∈ J, 0 < fold*(m*n) ∧ Odd (fold*(m*n)) ∧ fold*(m*n) ≤ center)
    (tl : X/2 ≤ (center:ℝ)/(2*fold)) (tu : ((center:ℝ)+2*halfRadius winLength)/(2*fold) ≤ X) :
    let r := (halfRadius winLength:ℝ)/((2*fold:ℕ):ℝ)
    let Q := (M:ℝ)*N/(2*r)
    Bounded I J (fun m n => (discrepancy winLength center (fold*(m*n)) : ℂ))
      (r*min (uniformPrice M N X E rho Q) (smallPrice M N X E rho Q)) := by
  intro r Q a b ha hb
  let stop := fun _ : ℕ => 2*M
  have bound := ImprovedFoldFourier.prices widthTwo fp mp np xp I J a b stop long short recip density rho0
    ha hb fits tl tu
  change ‖MonotoneGateBlockFourierAudit.rectangle winLength center fold I J a b stop‖ ≤ _ at bound
  unfold MonotoneGateBlockFourierAudit.rectangle at bound
  have eq : (∑ m∈I,∑ d∈J,a m*MonotoneGateBlockFourierAudit.gatedCoeff stop b m d*
      (discrepancy winLength center (fold*(m*d)):ℂ)) =
      ∑ m∈I,∑ d∈J,a m*b d*(discrepancy winLength center (fold*(m*d)):ℂ) := by
    apply sum_congr rfl
    intro m hm
    apply sum_congr rfl
    intro d _
    unfold MonotoneGateBlockFourierAudit.gatedCoeff stop
    rw [ite_eq_left (mem_Ico.mp (long hm)).2]
  rwa [eq] at bound

/-- On every Möbius quotient, the phase support comes from the original
odd arguments. The quotient rectangle uses the same tensor theorem. -/
theorem bounded_fold {winLength center e M N : ℕ} {X E rho : ℝ}
    (widthTwo : 2 ≤ winLength) (ep : 0 < e) (mp : 0 < M) (np : 0 < N) (xp : 0 < X)
    (I J : Finset ℕ) (long : I ⊆ Ico M (2*M)) (short : J ⊆ Ico N (2*N))
    (longOdd : ∀ m ∈ I, Odd m) (shortOdd : ∀ n ∈ J, Odd n)
    (area : 4*M*N ≤ center)
    (recip : (∑ m ∈ dividedAxis I e, 1/(m:ℝ)^2) ≤ E)
    (density : ((dividedAxis J e).card:ℝ) ≤ rho*quotientBase N e) (rho0 : 0 ≤ rho)
    (tl : X/2 ≤ (center:ℝ)/(2*(e^2:ℕ)))
    (tu : ((center:ℝ)+2*halfRadius winLength)/(2*(e^2:ℕ)) ≤ X) :
    let r := (halfRadius winLength:ℝ)/((2*e^2:ℕ):ℝ)
    let Q := (quotientBase M e:ℝ)*quotientBase N e/(2*r)
    Bounded (dividedAxis I e) (dividedAxis J e)
      (fun m n => (discrepancy winLength center (e^2*(m*n)) : ℂ))
      (r * min (uniformPrice (quotientBase M e) (quotientBase N e) X E rho Q)
        (smallPrice (quotientBase M e) (quotientBase N e) X E rho Q)) := by
  have foldedShort (n : ℕ) (hn : n ∈ dividedAxis J e) := (mem_Ico.mp (dividedAxis_box ep short hn))
  have bounds (n : ℕ) (hn : n ∈ dividedAxis J e) :
      quotientBase N e ≤ n ∧ n < 2*quotientBase N e ∧ Odd n :=
    ⟨(foldedShort n hn).1, (foldedShort n hn).2, (Nat.odd_mul.mp
      (shortOdd _ ((mem_dividedAxis ep).mp hn))).2⟩
  have fits (m : ℕ) (hm : m ∈ dividedAxis I e) (n : ℕ) (hn : n ∈ dividedAxis J e) :
      0 < e^2*(m*n) ∧ Odd (e^2*(m*n)) ∧ e^2*(m*n) ≤ center := by
    have hi := (mem_dividedAxis ep).mp hm
    have hj := (mem_dividedAxis ep).mp hn
    rcases mem_Ico.mp (long hi) with ⟨ml, mu⟩
    rcases mem_Ico.mp (short hj) with ⟨nl, nu⟩
    rw [show e^2*(m*n) = (e*m)*(e*n) by ring]
    refine ⟨Nat.mul_pos (mp.trans_le ml) (np.trans_le nl), Nat.odd_mul.mpr ⟨longOdd _ hi, shortOdd _ hj⟩, ?_⟩
    exact (Nat.mul_le_mul mu.le nu.le).trans (by
      calc
        (2*M)*(2*N) = 4*M*N := by ring
        _ ≤ center := area)
  exact bounded_discrepancy widthTwo (pow_pos ep _) (quotientBase_pos mp ep) (quotientBase_pos np ep) xp
    _ _ (dividedAxis_box ep long) bounds recip density rho0 fits tl tu

/-- Exact quotient price, also used with the identity divisor. -/
def quotientPrice (n A B e M N : ℕ) (E rho : ℝ) : ℝ :=
  let X := reference n / ((2*e^2:ℕ):ℝ)
  let r := (halfRadius (B-A):ℝ)/((2*e^2:ℕ):ℝ)
  let M' := quotientBase M e
  let N' := quotientBase N e
  let Q := (M':ℝ)*N'/(2*r)
  r * min (uniformPrice M' N' X E rho Q) (smallPrice M' N' X E rho Q)

/-- Price the actual odd discrepancy on short-long quotient axes. A
bound on the short quotient cardinality can include the two-prime
density discount. -/
theorem quotient_discrepancy {n A B e M N : ℕ} {E rho : ℝ}
    (hn : 2 ≤ n) (ha : n^2 ≤ A) (hab : A ≤ B) (hb : B ≤ n^2+2*n) (wide : 2 ≤ B-A)
    (height : 8 ≤ logReference n) (ep : 0 < e) (mp : 0 < M) (np : 0 < N)
    (I J : Finset ℕ) (longBox : I ⊆ Ico M (2*M)) (shortBox : J ⊆ Ico N (2*N))
    (longOdd : ∀ m ∈ I, Odd m) (shortOdd : ∀ d ∈ J, Odd d)
    (degree : log (M:ℝ)+log (N:ℝ) ≤ (11/20:ℝ)*logReference n)
    (recip : (∑ m ∈ dividedAxis I e, 1/(m:ℝ)^2) ≤ E)
    (density : ((dividedAxis J e).card:ℝ) ≤ rho*quotientBase N e) (rho0 : 0 ≤ rho) :
    Bounded (dividedAxis J e) (dividedAxis I e)
      (fun d m => (ScoreSieveOddTent.discrepancy (B-A) A ((e*d)*(e*m)):ℂ))
      (quotientPrice n A B e M N E rho) := by
  let X := reference n / ((2*e^2:ℕ):ℝ)
  have refPos : 0 < reference n := by positivity
  have xp : 0 < X := by dsimp [X]; exact div_pos refPos (by positivity)
  have center : reference n/2 ≤ A := by
    have base := PrefixRectangle.actual_window_scale (fold:=1) hn ha hab hb (by decide)
    have lo := base.1
    norm_num at lo
    push_cast
    linarith only [lo]
  have area := ShiftedIdentityTensor.moduli_below_center refPos height mp np degree center
  obtain ⟨tl,tu⟩ := PrefixRectangle.actual_window_scale hn ha hab hb (pow_pos ep 2)
  have raw := bounded_fold (X:=X) wide ep mp np xp I J longBox shortBox longOdd
    shortOdd area recip density rho0 (by simpa [X] using tl) (by simpa [X] using tu)
  let F (d m : ℕ) := (ScoreSieveOddTent.discrepancy (B-A) A (e^2*(m*d)):ℂ)
  have turn : Bounded (dividedAxis J e) (dividedAxis I e) F (quotientPrice n A B e M N E rho) := by
    intro x y hx hy
    have swapped := raw y x hy hx
    change ‖∑ m ∈ dividedAxis I e, ∑ d ∈ dividedAxis J e, y m*x d*F d m‖ ≤ _ at swapped
    rw [sum_comm] at swapped
    have eq : (∑ d ∈ dividedAxis J e, ∑ m ∈ dividedAxis I e, x d*y m*F d m) =
        ∑ d ∈ dividedAxis J e, ∑ m ∈ dividedAxis I e, y m*x d*F d m :=
      sum_congr rfl fun d _ => sum_congr rfl fun m _ => by rw [mul_comm (x d) (y m)]
    rw [eq]
    exact swapped
  exact PrefixPacket.bounded_extOn turn (fun d _ m _ => by
    dsimp [F]
    rw [show e^2*(m*d) = (e*d)*(e*m) by ring])

theorem quotientPrice_nonneg (n A B e M N : ℕ) (E rho : ℝ) (rho0 : 0 ≤ rho) :
    0 ≤ quotientPrice n A B e M N E rho := by
  unfold quotientPrice uniformPrice smallPrice
    ScoreSieveFrequencyBoxExperiment.diagonal ScoreSieveFrequencyBoxExperiment.inverse
    ScoreSieveFrequencyBoxExperiment.positive
  positivity

theorem scale_prices (M N : ℕ) (X E rho Q : ℝ) {a : ℝ} (a0 : 0 ≤ a) :
    let scaled := a^2*E
    uniformPrice M N X scaled rho Q = a*uniformPrice M N X E rho Q ∧
      smallPrice M N X scaled rho Q = a*smallPrice M N X E rho Q := by
  intro scaled
  have take_out (x : ℝ) : sqrt (a^2*x) = a*sqrt x := by rw [sqrt_mul (sq_nonneg _),sqrt_sq a0]
  have d : diagonal M N scaled = a*diagonal M N E := by
    unfold diagonal
    rw [show scaled*M*2*(4+log N/2)/N = a^2*(E*M*2*(4+log N/2)/N) by unfold scaled; ring,
      take_out]
  have p : positive M N X scaled rho = a*positive M N X E rho := by
    unfold positive
    rw [show scaled*32*sqrt (2*X/(M*N)) = a^2*(E*32*sqrt (2*X/(M*N))) by unfold scaled; ring,
      take_out]
    ring
  have u : inverse M N X scaled rho = a*inverse M N X E rho := by
    unfold inverse
    rw [show scaled*16*M*sqrt (8*M*(N:ℝ)^2/X) = a^2*(E*16*M*sqrt (8*M*(N:ℝ)^2/X)) by
      unfold scaled; ring, take_out]
    ring
  constructor <;> simp only [uniformPrice,smallPrice,d,p,u] <;> ring

theorem scale_quotient (n A B e M N : ℕ) (E rho : ℝ) {a : ℝ} (a0 : 0 ≤ a) :
    quotientPrice n A B e M N (a^2*E) rho = a*quotientPrice n A B e M N E rho := by
  simp only [quotientPrice]
  obtain ⟨big,small⟩ := scale_prices _ _ _ E rho _ a0
  rw [big,small,←mul_min_of_nonneg _ _ a0]
  ring

theorem quotient_energy (n A B e M N : ℕ) {E : ℝ} (rho : ℝ) (E0 : 0 ≤ E) :
    quotientPrice n A B e M N E rho = sqrt E * quotientPrice n A B e M N 1 rho := by
  calc
    _ = quotientPrice n A B e M N ((sqrt E)^2*1) rho := by rw [sq_sqrt E0,mul_one]
    _ = _ := scale_quotient n A B e M N 1 rho (sqrt_nonneg E)

#print axioms quotient_discrepancy
#print axioms quotient_energy

end
end OppermannP2.ShiftedFoldTensor
