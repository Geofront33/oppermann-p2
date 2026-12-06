import OppermannP2.Analytic.HeadTail.HeadTailFoldTransportAudit
import OppermannP2.Analytic.HeadTail.PrefixRectangleAudit

/-! The low-mark masks and the analytic rectangle share the same
quotient coordinates. The raw tensor retains the supplied row density. -/
namespace OppermannP2.HeadTailBoxKernel

open Finset Real LegendreP2.Comparison
open TentTailCount (reference logReference)
open ScoreSieveCoprime ScoreSieveWordMasks HeadTailFoldTransport
open ScoreSievePrefixFourierKernelExperiment (uniformPrice smallPrice)
open EulerScoreLaw (law)
open ScoreSievePhysicalAxes ScoreSievePhysicalPackets
open private transport_lt from OppermannP2.Analytic.ScoreSieveWordMasksTransport

noncomputable section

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
    (height : 1000 ≤ logReference n) (ep : 0 < e) (mp : 0 < M) (np : 0 < N)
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
  have area := PrefixRectangle.moduli_below_center refPos height mp np degree center
  obtain ⟨tl,tu⟩ := PrefixRectangle.actual_window_scale hn ha hab hb (pow_pos ep 2)
  have raw := PrefixRectangle.bounded_fold (X:=X) wide ep mp np xp I J longBox shortBox longOdd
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

/-- The same rank comparison is charged after the interval transport
in both the ordinary and folded tail cases. -/
def tailFee (e : ℕ) (J : ℝ) : ℝ :=
  J * (if e=1 then (2*J+1)^2 else 4*J+1)

def headFee (e : ℕ) (J : ℝ) : ℝ := if e=1 then 2*J+1 else 1

/-- Transport the two key intervals and one remaining tail rank test
on the same quotient rectangle, with or without a nonidentity fold. -/
theorem tail_intervals_when_folded {n e D : ℕ} [NeZero D] {terminal : ℕ → ℤ}
    {rows cols : Finset ℕ} {K : ℕ → ℕ → ℂ} {S y : ℝ} (ep : 0 < e)
    (choices : ∀ q ∈ ordinarySet (reference n), ∃ w > 0, (terminal q,w) ∈ law q)
    (valid : ∀ m ∈ rows, rowOK n m) (pos : ∀ c ∈ cols, 0 < c)
    (bound : Bounded (dividedAxis rows e) (dividedAxis cols e) K S)
    (S0 : 0 ≤ S) (pad : Padding D y)
    (x₁ x₂ seam₁ seam₂ lo₁ hi₁ lo₂ hi₂ : ℕ → ℕ)
    (hx₁ : ∀ a, x₁ a < D) (hx₂ : ∀ a, x₂ a < D)
    (hs₁ : ∀ b, seam₁ b+1 < D) (hs₂ : ∀ b, seam₂ b < D)
    (hl₁ : ∀ b, lo₁ b < D) (hh₁ : ∀ b, hi₁ b < D) (hl₂ : ∀ b, lo₂ b < D)
    (readRow : 1 < e → ∀ a ∈ dividedAxis rows e,
      x₁ a = headKey terminal (e*a) ∧ x₂ a = tailKey terminal (e*a))
    (readCol : 1 < e → ∀ b ∈ dividedAxis cols e,
      seam₁ b = topKey n terminal (e*b) ∧ seam₂ b = botKey n terminal (e*b))
    (k₁ k₂ ku n₁ n₂ nu : ℕ → ℕ) (eligible₁ eligible₂ : ℕ → Prop)
    (rankLeft rankRight : ℕ → ℕ) (rL : ∀ a, rankLeft a < D) (rR : ∀ b, rankRight b < D) :
    Bounded (dividedAxis rows e) (dividedAxis cols e) (fun i j =>
      bit (rankLeft i < rankRight j) *
      (bit (lo₁ j ≤ x₁ i ∧ x₁ i < hi₁ j) *
      bit (lo₂ j ≤ x₂ i ∧ x₂ i < hi₂ j) *
      twoSeamWeight (seam₁ j) (x₁ i) (x₂ i) (seam₂ j)
        (bit (eligible₁ i) * tieWeight (k₁ i) (n₁ j))
        (bit (eligible₂ i) * tieWeight (k₂ i) (n₂ j))
        (bit (eligible₁ i) * bit (eligible₂ i) *
          jointTie (x₁ i) (x₂ i) (k₁ i) (k₂ i) (ku i) (n₁ j) (n₂ j) (nu j)) * K i j))
      (tailFee e (comparisonCost y) * S) := by
  let J := comparisonCost y
  let interiorCost := if e=1 then (2*J)^2*S else 0
  have J0 : 0 ≤ J := pad.nonneg
  have C0 : 0 ≤ interiorCost := by unfold interiorCost; split <;> positivity
  have bothStrict : Bounded (dividedAxis rows e) (dividedAxis cols e) (fun i j =>
      bit (max (seam₁ j+1) (lo₁ j) ≤ x₁ i ∧ x₁ i < hi₁ j) *
        (bit (lo₂ j ≤ x₂ i ∧ x₂ i < min (seam₂ j) (hi₂ j)) * K i j)) interiorCost := by
    by_cases one : e=1
    · have rhs := HeadTailIntervalTransport.transport_interval bound S0 pad x₂ lo₂
        (fun j => min (seam₂ j) (hi₂ j)) hx₂ hl₂ (fun j => (min_le_left ..).trans_lt (hs₂ j))
      have lhs := HeadTailIntervalTransport.transport_interval rhs (by positivity : 0 ≤ (2*J)*S)
        pad x₁ (fun j => max (seam₁ j+1) (lo₁ j)) hi₁ hx₁ (fun j => max_lt (hs₁ j) (hl₁ j)) hh₁
      have price : interiorCost = (2*J)*((2*J)*S) := by unfold interiorCost; rw [ite_eq_left one]; ring
      rwa [price]
    · have price : interiorCost = 0 := ite_eq_right one
      rw [price]
      have he : 1 < e := by omega
      exact folded_strict_block he choices valid pos
        x₁ x₂ seam₁ seam₂ lo₁ hi₁ lo₂ hi₂ (readRow he) (readCol he)
  have part := HeadTailIntervalTransport.transport_cut_seams bound S0 pad
    x₁ x₂ seam₁ seam₂ lo₁ hi₁ lo₂ hi₂ hx₁ hx₂ hs₁ hs₂ hl₁ hh₁ hl₂
    k₁ k₂ ku n₁ n₂ nu eligible₁ eligible₂ bothStrict
  have finish := transport_lt part (by positivity : 0 ≤ interiorCost+(4*J+1)*S)
    pad rankLeft rankRight rL rR
  have price : tailFee e J*S = J*(interiorCost+(4*J+1)*S) := by
    unfold tailFee interiorCost
    split <;> ring
  rwa [price]

theorem tail_intervals {n e D : ℕ} [NeZero D] {terminal : ℕ → ℤ}
    {rows cols : Finset ℕ} {K : ℕ → ℕ → ℂ} {S y : ℝ} (ep : 0 < e)
    (choices : ∀ q ∈ ordinarySet (reference n), ∃ w > 0, (terminal q,w) ∈ law q)
    (valid : ∀ m ∈ rows, rowOK n m) (pos : ∀ c ∈ cols, 0 < c)
    (bound : Bounded (dividedAxis rows e) (dividedAxis cols e) K S)
    (S0 : 0 ≤ S) (pad : Padding D y)
    (x₁ x₂ seam₁ seam₂ lo₁ hi₁ lo₂ hi₂ : ℕ → ℕ)
    (hx₁ : ∀ a, x₁ a < D) (hx₂ : ∀ a, x₂ a < D)
    (hs₁ : ∀ b, seam₁ b+1 < D) (hs₂ : ∀ b, seam₂ b < D)
    (hl₁ : ∀ b, lo₁ b < D) (hh₁ : ∀ b, hi₁ b < D) (hl₂ : ∀ b, lo₂ b < D)
    (readRow : ∀ a ∈ dividedAxis rows e,
      x₁ a = headKey terminal (e*a) ∧ x₂ a = tailKey terminal (e*a))
    (readCol : ∀ b ∈ dividedAxis cols e,
      seam₁ b = topKey n terminal (e*b) ∧ seam₂ b = botKey n terminal (e*b))
    (k₁ k₂ ku n₁ n₂ nu : ℕ → ℕ) (eligible₁ eligible₂ : ℕ → Prop)
    (rankLeft rankRight : ℕ → ℕ) (rL : ∀ a, rankLeft a < D) (rR : ∀ b, rankRight b < D) :
    Bounded (dividedAxis rows e) (dividedAxis cols e) (fun i j =>
      bit (rankLeft i < rankRight j) *
      (bit (lo₁ j ≤ x₁ i ∧ x₁ i < hi₁ j) *
      bit (lo₂ j ≤ x₂ i ∧ x₂ i < hi₂ j) *
      twoSeamWeight (seam₁ j) (x₁ i) (x₂ i) (seam₂ j)
        (bit (eligible₁ i) * tieWeight (k₁ i) (n₁ j))
        (bit (eligible₂ i) * tieWeight (k₂ i) (n₂ j))
        (bit (eligible₁ i) * bit (eligible₂ i) *
          jointTie (x₁ i) (x₂ i) (k₁ i) (k₂ i) (ku i) (n₁ j) (n₂ j) (nu j)) * K i j))
      (tailFee e (comparisonCost y) * S) :=
  tail_intervals_when_folded ep choices valid pos bound S0 pad x₁ x₂ seam₁ seam₂ lo₁ hi₁ lo₂ hi₂
    hx₁ hx₂ hs₁ hs₂ hl₁ hh₁ hl₂ (fun _ => readRow) (fun _ => readCol)
    k₁ k₂ ku n₁ n₂ nu eligible₁ eligible₂ rankLeft rankRight rL rR

/-- The head-only packet uses one interval and its tied boundary. -/
theorem head_interval {n e D : ℕ} [NeZero D] {terminal : ℕ → ℤ}
    {rows cols : Finset ℕ} {K : ℕ → ℕ → ℂ} {S y : ℝ} (ep : 0 < e)
    (choices : ∀ q ∈ ordinarySet (reference n), ∃ w > 0, (terminal q,w) ∈ law q)
    (valid : ∀ m ∈ rows, rowOK n m) (pos : ∀ c ∈ cols, 0 < c)
    (headOnly : ∀ m ∈ rows, (rowWord m).drop 1 = [])
    (bound : Bounded (dividedAxis rows e) (dividedAxis cols e) K S)
    (S0 : 0 ≤ S) (pad : Padding D y)
    (x seam lo hi : ℕ → ℕ) (hx : ∀ a, x a < D)
    (hs : ∀ b, seam b+1 < D) (hl : ∀ b, lo b < D) (hh : ∀ b, hi b < D)
    (readRow : ∀ a ∈ dividedAxis rows e, x a = headKey terminal (e*a))
    (readCol : ∀ b ∈ dividedAxis cols e, seam b = topKey n terminal (e*b))
    (k w : ℕ → ℕ) (eligible : ℕ → Prop) :
    Bounded (dividedAxis rows e) (dividedAxis cols e) (fun i j =>
      bit (lo j ≤ x i ∧ x i < hi j) *
      seamWeight (seam j) (x i) (bit (eligible i) * tieWeight (k i) (w j)) * K i j)
      (headFee e (comparisonCost y) * S) := by
  unfold headFee
  split
  · exact HeadTailIntervalTransport.transport_cut_seam bound S0 pad x seam lo hi hx hs hl hh k w eligible
  · simpa only [one_mul] using folded_cut_seam (by omega) choices valid pos headOnly bound
      x seam lo hi hx (fun b => (Nat.lt_succ_self _).trans (hs b)) readRow readCol k w eligible

/-- The raw min price can be passed directly to transport lemmas. -/
theorem quotientPrice_nonneg (n A B e M N : ℕ) (E rho : ℝ) (rho0 : 0 ≤ rho) :
    0 ≤ quotientPrice n A B e M N E rho := by
  unfold quotientPrice uniformPrice smallPrice
    ScoreSieveFrequencyBoxExperiment.diagonal ScoreSieveFrequencyBoxExperiment.inverse
    ScoreSieveFrequencyBoxExperiment.positive
  positivity

@[simp] theorem divided_axis_identity (I : Finset ℕ) : dividedAxis I 1 = I := by
  ext d
  rw [mem_dividedAxis (by decide : 0 < (1:ℕ)),one_mul]

#print axioms quotientPrice_nonneg

#print axioms quotient_discrepancy
#print axioms tail_intervals
#print axioms tail_intervals_when_folded
#print axioms head_interval

end
end OppermannP2.HeadTailBoxKernel
