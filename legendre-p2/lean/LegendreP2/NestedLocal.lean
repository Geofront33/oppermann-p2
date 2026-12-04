module

public import LegendreP2.NestedAssembly

@[expose] public section

namespace LegendreP2.NestedAssembly
open Finset NestedModel NestedQuadrature NestedConclusion
open scoped Classical
noncomputable section

def Vs (n : ℕ) := BlockSieve.V (small n).toFinset
def Vb (n : ℕ) := BlockSieve.V (ordinary n).toFinset

theorem density_product (n : ℕ) : Vs n*Vb n=BlockSieve.V (sieving n) := by
  have dis : Disjoint (small n).toFinset (ordinary n).toFinset := by
    apply disjoint_left.mpr; intro p a b
    have x := (mem_filter.mp ((Finset.mem_sort ..).mp (List.mem_toFinset.mp a))).2
    exact x.not_ge (mem_filter.mp ((Finset.mem_sort ..).mp (List.mem_toFinset.mp b))).2
  have allp : (small n).toFinset ∪ (ordinary n).toFinset=sieving n := by
    ext p; simp only [mem_union,List.mem_toFinset,small,ordinary,mem_sort,mem_filter]
    by_cases h : (p:ℝ)<Real.exp 15 <;> simp_all
  unfold Vs Vb BlockSieve.V
  rw [←Finset.prod_union dis,allp]

def smallMean (n : ℕ) (b : Bool) := sw n NestedDivisors.reciprocal b / Vs n
def largeMean (n p : ℕ) (b : Bool) := bw n p NestedDivisors.reciprocal b / Vb n
def marksMean (n : ℕ) :=
  ∑ p ∈ marked n,Richert.unitCharge (y n) p * largeMean n p true / p
def c₀ : ℝ := 2*Real.exp Real.eulerMascheroniConstant
def s₀ : ℝ := 0.55/0.124
def lowerModel := c₀*Real.log (s₀-1)/s₀-0.00012*110*(3/s₀)*Real.exp (2-s₀)
def markModel (n : ℕ) := 1.000001*(c₀*(∑ p ∈ marked n,(p:ℝ)⁻¹*qWeight (Real.log p/L n))+
  0.00012*109*(∑ p ∈ marked n,(p:ℝ)⁻¹*wWeight (Real.log p/L n)))

private theorem pos_s (n : ℕ) : 0<Vs n := by
  apply BlockSieve.V_pos; intro p h
  exact (Nat.mem_primesBelow.mp (mem_filter.mp ((Finset.mem_sort ..).mp (List.mem_toFinset.mp h))).1).2

private theorem pos_b (n : ℕ) : 0<Vb n := by
  apply BlockSieve.V_pos; intro p h
  exact (Nat.mem_primesBelow.mp (mem_filter.mp ((Finset.mem_sort ..).mp (List.mem_toFinset.mp h))).1).2

theorem main_exact (n : ℕ) : combine n (main n) =
    volume n*((3-(b:ℝ))*(smallMean n true*largeMean n 1 false -
      (smallMean n true-smallMean n false)*largeMean n 1 true) - smallMean n true*marksMean n) := by
  have splitV : volume n=2*(n:ℝ)*(Vs n*Vb n) := by rw [volume,density_product]
  have one (a b' : Bool) (p : ℕ) : main n a b' p =
      volume n*smallMean n a*largeMean n p b'/p := by
    dsimp only [main,smallMean,largeMean]
    rw [splitV]
    field_simp [(pos_s n).ne',(pos_b n).ne']
  unfold combine
  simp only [one,Nat.cast_one,div_one,marksMean]
  have eqn := sum_congr (s₁:=marked n) rfl (fun p _ =>
    (show Richert.unitCharge (y n) p*(volume n*smallMean n true*largeMean n p true/(p:ℝ))=
      (volume n*smallMean n true)*(Richert.unitCharge (y n) p*largeMean n p true/(p:ℝ)) by ring))
  rw [eqn,←Finset.mul_sum]
  ring

private theorem lowerModel_positive : 0 < lowerModel := by
  have g := gamma_lower
  change (3.562:ℝ) ≤ c₀ at g
  have lg := (MainTerm.log_bounds (213/62) 1 2 15 (by norm_num) (by decide +kernel) (by decide +kernel)).1
  have hlog : (1:ℝ) < Real.log (s₀-1) := by
    have e : s₀-1=((213/62:ℚ):ℝ) := by norm_num [s₀]
    rw [e]; simpa only [Rat.cast_one] using lg
  have hcap : Real.exp (2-s₀) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num [s₀])
  have hmain := mul_le_mul g hlog.le (by norm_num : (0:ℝ)≤1) (by linarith : 0≤c₀)
  unfold lowerModel
  have sp : 0<s₀ := by norm_num [s₀]
  have hlarge := div_le_div_of_nonneg_right hmain sp.le
  have he := mul_le_mul_of_nonneg_left hcap (by norm_num [s₀] : (0:ℝ)≤0.00012*110*(3/s₀))
  have bounded : 0.00012*110*(3/s₀)*Real.exp (2-s₀) ≤ 0.00012*110*(3/s₀) := by simpa only [mul_one] using he
  apply sub_pos.mpr
  exact bounded.trans_lt ((by norm_num [s₀] : 0.00012*110*(3/s₀)<3.562*1/s₀).trans_le hlarge)

/-- This bound on the normalized marked upper sieve follows from its
pointwise linear-sieve model, with the full damped sums already certified. -/
theorem markModel_upper {C : ℝ} (hd : Cutpoints.Dusart56 C) {n : ℕ} (hl : 8900≤L n) :
    markModel n ≤ 0.91 := by
  have h := full_prime_sums hd hl (marked n) (by
    intro p h; obtain ⟨pm,lo⟩ := mem_filter.mp h
    exact ⟨(Nat.mem_primesBelow.mp pm).2,lo,(Nat.lt_ceil.mp (Nat.mem_primesBelow.mp pm).1).le⟩)
  have pc : 0≤c₀ := by unfold c₀; positivity
  have cu : c₀≤3.563 := gamma_upper.le
  have main := mul_le_mul_of_nonneg_left h.1.le pc
  have cap := mul_le_mul_of_nonneg_right cu (by norm_num : (0:ℝ)≤0.246150)
  unfold markModel; linarith only [main,cap,h.2.le]

theorem small_brackets (n : ℕ) : smallMean n false ≤ 1 ∧ 1 ≤ smallMean n true := by
  let f (p : ℕ) := 1-NestedDivisors.reciprocal p
  have id : ((small n).map f).prod = Vs n := by
    have nd : (small n).Nodup := Finset.sort_nodup ..
    rw [←List.prod_toFinset f nd]
    rfl
  have h := NestedWeights.brackets NestedWeights.smallNext NestedWeights.smallTest
    NestedDivisors.reciprocal 0 (small n) (by
      intro p hp
      have pr := (Nat.mem_primesBelow.mp (mem_filter.mp ((Finset.mem_sort ..).mp hp)).1).2
      have pp : (1:ℝ)<p := by exact_mod_cast pr.one_lt
      exact ⟨inv_nonneg.mpr (by positivity),(inv_lt_one_of_one_lt₀ pp).le⟩)
  change sw n NestedDivisors.reciprocal false ≤ ((small n).map f).prod ∧
    ((small n).map f).prod ≤ sw n NestedDivisors.reciprocal true at h
  rw [id] at h
  exact ⟨(div_le_one (pos_s n)).mpr h.1,(one_le_div (pos_s n)).mpr h.2⟩

/-- Once the local linear sieve controls the three ordinary means and the
two finite presieve means have been certified, the model lower bound
holds for the actual density combination with its signed correction. -/
theorem local_main {C : ℝ} (hd : Cutpoints.Dusart56 C) {n : ℕ} (hl : 8900≤L n)
    (slo : 0.998621 ≤ smallMean n false) (shi : smallMean n true ≤ 1.001405)
    (lo : lowerModel ≤ largeMean n 1 false) (hi : largeMean n 1 true ≤ 1.21)
    (mark : marksMean n ≤ markModel n) : model n*volume n ≤ combine n (main n) := by
  have sone := (small_brackets n).2
  have sgap := (small_brackets n).1.trans sone
  let lam : ℝ := 3-(b:ℝ)
  have lp : 0≤lam := by norm_num [lam,b]
  have low := mul_le_mul sone lo lowerModel_positive.le (by linarith : 0 ≤ smallMean n true)
  have diff : smallMean n true-smallMean n false ≤ 0.002784 := by linarith
  have loss₁ := (mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr sgap)).trans
    (mul_le_mul_of_nonneg_right diff (by norm_num : (0:ℝ)≤1.21))
  have upper := mark.trans (markModel_upper hd hl)
  have loss₂ := (mul_le_mul_of_nonneg_left upper (sub_nonneg.mpr sone)).trans
    (mul_le_mul_of_nonneg_right (by linarith only [shi] : smallMean n true-1≤0.001405) (by norm_num : (0:ℝ)≤0.91))
  have ba := mul_le_mul_of_nonneg_left (sub_le_sub low loss₁) lp
  have id : model n = lam*lowerModel - markModel n - lam*1.21*0.002784-0.91*0.001405 := by
    dsimp [model,lam,lowerModel,markModel,s₀,c₀,b]
    push_cast; ring
  rw [main_exact,id,mul_comm _ (volume n)]
  apply mul_le_mul_of_nonneg_left _ (by
    dsimp [volume]; rw [←density_product]; exact mul_nonneg (by positivity) (mul_nonneg (pos_s n).le (pos_b n).le))
  change _ ≤ lam*_ - _
  linarith only [ba,mark,loss₂]

/-- Sum the individual marked upper-sieve bounds without any uniformity
assumption on p beyond the range of the actual mark. -/
theorem marks_of_pointwise {n : ℕ}
    (h : ∀ p∈marked n, let x:=Real.log p/L n; Richert.unitCharge (y n) p * largeMean n p true ≤
        1.000001*(c₀*qWeight x+0.00012*109*wWeight x)) : marksMean n ≤ markModel n := by
  calc
    _ ≤ ∑ p ∈ marked n, (1.000001*(c₀*qWeight (Real.log p/L n)+0.00012*109*wWeight (Real.log p/L n)))/(p:ℝ) :=
      sum_le_sum (fun p hp => div_le_div_of_nonneg_right (h p hp) (Nat.cast_nonneg p))
    _ = _ := by
      dsimp only [markModel]
      simp only [Finset.mul_sum,mul_add]
      rw [←Finset.sum_add_distrib]
      apply sum_congr rfl; intro p _; ring

/-- Paper-level inputs for the remaining ordinary linear-sieve estimates.
All quantities are means of the actual finite Rosser support. -/
theorem main_of_sieve_bounds {C : ℝ} (hd : Cutpoints.Dusart56 C) {n : ℕ} (hl : 8900≤L n)
    (slo : 0.998621 ≤ smallMean n false) (shi : smallMean n true ≤ 1.001405)
    (lo : lowerModel ≤ largeMean n 1 false) (hi : largeMean n 1 true ≤ c₀/3 + 109*0.00012)
    (upper : ∀ p∈marked n, let x:=Real.log p/L n; Richert.unitCharge (y n) p * largeMean n p true ≤
        1.000001*(c₀*qWeight x+0.00012*109*wWeight x)) :
    model n*volume n ≤ combine n (main n) := by
  apply local_main hd hl slo shi lo _ (marks_of_pointwise upper)
  have g : c₀≤3.563 := gamma_upper.le
  linarith

end
end LegendreP2.NestedAssembly
