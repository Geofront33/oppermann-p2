import OppermannP2.Analytic.ScoreSieveWordMasksTransport
import OppermannP2.Analytic.ScoreSieveSpatialBudget

/-! Sum the local packet estimates with their base and marked weights. -/

namespace OppermannP2.ScoreSieveWordMasks

open Finset LegendreP2.Comparison
open private bounded_add bounded_ext from OppermannP2.Analytic.ScoreSieveWordMasksTransport

noncomputable section

theorem bounded_nonneg {α β : Type*} {I : Finset α} {J : Finset β}
    {K : α → β → ℂ} {S : ℝ} (h : Bounded I J K S) : 0 ≤ S := by
  simpa only [Pi.zero_apply,zero_mul,sum_const_zero,norm_zero] using
    h 0 0 (fun _ _ => by simp) (fun _ _ => by simp)

theorem bounded_conjugate {α β : Type*} {I : Finset α} {J : Finset β}
    {K : α → β → ℂ} {S : ℝ} (h : Bounded I J K S) :
    Bounded I J (fun i j => star (K i j)) S := by
  intro a b ha hb
  have bound := h (fun i => star (a i)) (fun j => star (b j))
    (fun i hi => by simpa using ha i hi) (fun j hj => by simpa using hb j hj)
  have eq : star (∑ i ∈ I, ∑ j ∈ J, star (a i)*star (b j)*K i j) =
      ∑ i ∈ I, ∑ j ∈ J, a i*b j*star (K i j) := by
    simp only [star_sum,star_mul,star_star]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  rw [← eq, norm_star]
  exact bound

/-- Taking the real part of a mask costs nothing on a real kernel. -/
theorem transport_real_mask {α β : Type*} {I : Finset α} {J : Finset β}
    {W : α → β → ℂ} {K : α → β → ℝ} {S : ℝ}
    (h : Bounded I J (fun i j => W i j*(K i j:ℂ)) S) :
    Bounded I J (fun i j => ((W i j).re:ℂ)*(K i j:ℂ)) S := by
  have joined := bounded_add h (bounded_conjugate h)
  intro a b ha hb
  have eq (i j) : a i*b j*(((W i j).re:ℂ)*(K i j:ℂ)) =
      (1/2:ℂ)*(a i*b j*(W i j*(K i j:ℂ)+star (W i j*(K i j:ℂ)))) := by
    have parts : (W i j + star (W i j)) = (2:ℂ)*((W i j).re:ℂ) := by
      apply Complex.ext <;> simp <;> ring
    have realStar : star (K i j:ℂ) = (K i j:ℂ) := by simp [Complex.star_def]
    rw [star_mul,realStar,mul_comm (K i j:ℂ) (star (W i j))]
    have add := congrArg (fun z : ℂ => z*(K i j:ℂ)) parts
    rw [add_mul,mul_assoc] at add
    rw [add]
    ring
  simp_rw [eq, ← mul_sum]
  rw [norm_mul,show ‖(1/2:ℂ)‖ = (1/2:ℝ) by norm_num [norm_div]]
  have bound := mul_le_mul_of_nonneg_left (joined a b ha hb) (by norm_num : (0:ℝ) ≤ 1/2)
  exact bound.trans_eq (by ring)

theorem transport_weighted_column {α β : Type*} {I : Finset α} {J : Finset β}
    {K : α → β → ℂ} {S a : ℝ} (h : Bounded I J K S) (ap : 0 < a)
    (w : β → ℝ) (bound : ∀ j ∈ J, |w j| ≤ a) :
    Bounded I J (fun i j => (w j:ℂ)*K i j) (a*S) := by
  intro u v hu hv
  let z (j : β) := v j*((w j/a:ℝ):ℂ)
  have norm_z j (hj : j ∈ J) : ‖z j‖ ≤ 1 := by
    have cap : ‖((w j/a:ℝ):ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos ap]
      exact (div_le_one ap).mpr (bound j hj)
    rw [show z j = v j*((w j/a:ℝ):ℂ) by rfl, norm_mul]
    exact (mul_le_mul (hv j hj) cap (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have scaled : (∑ i ∈ I, ∑ j ∈ J, u i*v j*((w j:ℂ)*K i j)) =
      (a:ℂ) * ∑ i ∈ I, ∑ j ∈ J, u i*z j*K i j := by
    simp only [mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    have ne : (a:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ap.ne'
    simp only [z,Complex.ofReal_div]
    field_simp
  rw [scaled,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ap]
  exact mul_le_mul_of_nonneg_left (h u z hu norm_z) ap.le

theorem transport_packet_sum {α β ι : Type*} {I : Finset α} {J : Finset β} (G : Finset ι)
    (K : ι → α → β → ℂ) (price : ι → ℝ) (h : ∀ t ∈ G, Bounded I J (K t) (price t)) :
    Bounded I J (fun i j => ∑ t ∈ G, K t i j) (∑ t ∈ G, price t) := by
  intro a b ha hb
  have eq : (∑ i ∈ I, ∑ j ∈ J, a i*b j*(∑ t ∈ G, K t i j)) =
      ∑ t ∈ G, ∑ i ∈ I, ∑ j ∈ J, a i*b j*K t i j := by
    simp only [mul_sum]
    simp_rw [sum_comm (s:=J) (t:=G)]
    rw [sum_comm]
  rw [eq]
  exact (norm_sum_le ..).trans (sum_le_sum fun t ht => h t ht a b ha hb)

theorem transport_weighted_pair {α β : Type*} {I : Finset α} {J : Finset β}
    {K F G : α → β → ℂ} {S T : ℝ}
    (base : Bounded I J (fun i j => F i j*K i j) S)
    (marked : Bounded I J (fun i j => G i j*K i j) T)
    (a b : β → ℝ) (ha : ∀ j ∈ J, |a j| ≤ 0.896) (hb : ∀ j ∈ J, |b j| ≤ 0.74) :
    Bounded I J (fun i j => ((a j:ℂ)*F i j+(b j:ℂ)*G i j)*K i j) (0.896*S+0.74*T) := by
  have first := transport_weighted_column base (by norm_num : (0:ℝ) < 0.896) a ha
  have second := transport_weighted_column marked (by norm_num : (0:ℝ) < 0.74) b hb
  apply bounded_ext (bounded_add first second)
  intro i j
  ring

/-- Base and marked row-only terms carry one coupled level test in total
per marked coefficient. Signs may be included in either set of weights. -/
theorem transport_weighted_row_pair {α β : Type*} {I : Finset α} {J : Finset β}
    {K : α → β → ℂ} {S y : ℝ} {D levelMax : ℕ} [NeZero D]
    (hK : Bounded I J K S) (hS : 0 ≤ S) (pad : Padding D y) (size : levelMax+2 < D)
    (terminal charge : ℕ → ℤ) (s : α → List ℕ) (baseLevel : ℕ) (markedLevel : β → ℕ)
    (a b : β → ℝ) (ha : ∀ j ∈ J, |a j| ≤ 0.896) (hb : ∀ j ∈ J, |b j| ≤ 0.74) :
    Bounded I J (fun i j =>
      ((a j:ℂ)*prefixMask terminal charge levelMax false s (fun _ => baseLevel) i j +
        (b j:ℂ)*prefixMask terminal charge levelMax true s markedLevel i j)*K i j)
      (ScoreSieveSpatialBudget.below (comparisonCost y)*S) := by
  have hbase := transport_row_packet hK hS pad size terminal charge false s (.base baseLevel)
  have hmarked := transport_row_packet hK hS pad size terminal charge true s (.marked markedLevel)
  have result := transport_weighted_pair hbase hmarked a b ha hb
  have total : 0.896*(AxisLevel.price (AxisLevel.base (β:=β) baseLevel) (comparisonCost y)*S) +
      0.74*(AxisLevel.price (.marked markedLevel) (comparisonCost y)*S) =
      ScoreSieveSpatialBudget.below (comparisonCost y)*S := by
    simp only [AxisLevel.price, ScoreSieveSpatialBudget.below]
    ring
  rw [total] at result
  exact result

theorem crossed_packet_budget (j S : ℝ) :
    let mixed := (2*j+1)*(j+1)*j^2
    let front := (j+1)*j
    4*(0.896*(mixed*S)+0.74*(mixed*j*S))+
      2*(0.896*(front*S)+0.74*(front*j*S))+
      2*(0.896*S+0.74*(j*S)) = ScoreSieveSpatialBudget.crossed j*S := by
  unfold ScoreSieveSpatialBudget.crossed
  dsimp only
  ring

/-- One crossed charge for the two prefix parities, the four pairs of
mixed-slot and column parities, and the two empty-column mixed slots. -/
theorem transport_crossed_family {α β : Type*} {I : Finset α} {J : Finset β}
    {K : α → β → ℂ} {j S : ℝ} (hj : 0 ≤ j) (hS : 0 ≤ S)
    (front empty : Bool → α → β → ℂ) (mixed : Bool × Bool → α → β → ℂ)
    (frontBound : ∀ p, Bounded I J (fun i c => front p i c*K i c)
      (0.896*((j+1)*j*S)+0.74*((j+1)*j*j*S)))
    (mixedBound : ∀ p, Bounded I J (fun i c => mixed p i c*K i c)
      (0.896*((j+1)^2*j^2*S)+0.74*((j+1)^2*j^2*j*S)))
    (emptyBound : ∀ p, Bounded I J (fun i c => empty p i c*K i c) (0.896*S+0.74*(j*S))) :
    Bounded I J (fun i c =>
      ((∑ p : Bool × Bool, mixed p i c) + (∑ p : Bool, front p i c) + ∑ p : Bool, empty p i c)*K i c)
      (ScoreSieveSpatialBudget.crossed j*S) := by
  let v := (j+1)^2*j^2
  let u := (j+1)*j
  let v' := (2*j+1)*(j+1)*j^2
  have price : v ≤ v' := by
    dsimp [v,v']
    rw [pow_two]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg j)
    exact mul_le_mul_of_nonneg_right (by linarith only [hj]) (by positivity)
  have m := transport_packet_sum (univ : Finset (Bool × Bool)) _ _ (fun p _ => mixedBound p)
  have f := transport_packet_sum (univ : Finset Bool) _ _ (fun p _ => frontBound p)
  have e := transport_packet_sum (univ : Finset Bool) _ _ (fun p _ => emptyBound p)
  have g := bounded_add (bounded_add m f) e
  have total : 4*(0.896*(v*S)+0.74*(v*j*S))+
      2*(0.896*(u*S)+0.74*(u*j*S))+2*(0.896*S+0.74*(j*S)) ≤
      ScoreSieveSpatialBudget.crossed j*S := by
    rw [← crossed_packet_budget j S]
    have f₀ := mul_le_mul_of_nonneg_right price hS
    have f₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right price hj) hS
    linarith only [f₀,f₁]
  intro a b ha hb
  have h := g a b ha hb
  apply le_trans _ total
  simpa only [sum_mul, add_mul, sum_const,nsmul_eq_mul,card_univ,Fintype.card_prod,Fintype.card_bool,
    Nat.reduceMul,Nat.cast_ofNat,u,v] using h

#print axioms transport_weighted_column
#print axioms transport_packet_sum
#print axioms transport_weighted_row_pair
#print axioms crossed_packet_budget
#print axioms transport_crossed_family
#print axioms transport_real_mask

end
end OppermannP2.ScoreSieveWordMasks
