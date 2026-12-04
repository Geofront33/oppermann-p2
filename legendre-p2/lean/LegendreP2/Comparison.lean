module

public import LegendreP2.FloorFourier

@[expose] public section

/-! Separated coefficients for the integer comparisons between the axes of
a Rosser rectangle. Binary signs give an explicit decomposition without a
discrete Fourier inversion theorem. -/

namespace LegendreP2.Comparison

noncomputable section
open scoped BigOperators

inductive Formula (α β : Type*) where
  | atom (a : α → ℂ) (b : β → ℂ) (ha : ∀ i, ‖a i‖ ≤ 1) (hb : ∀ j, ‖b j‖ ≤ 1)
  | scale (r : ℝ) (f : Formula α β)
  | add (f g : Formula α β)
  | mul (f g : Formula α β)

def Formula.value : Formula α β → α → β → ℂ
  | .atom a b _ _, i, j => a i*b j
  | .scale r f, i, j => r*f.value i j
  | .add f g, i, j => f.value i j+g.value i j
  | .mul f g, i, j => f.value i j*g.value i j

def Formula.cost : Formula α β → ℝ
  | .atom .. => 1
  | .scale r f => |r| * f.cost
  | .add f g => f.cost+g.cost
  | .mul f g => f.cost*g.cost

/-- Uniform bilinear norm bound on a pair of finite axes. -/
def Bounded (A : Finset α) (B : Finset β) (K : α → β → ℂ) (S : ℝ) :=
  ∀ (a : α → ℂ) (b : β → ℂ), (∀ i ∈ A, ‖a i‖ ≤ 1) → (∀ j ∈ B, ‖b j‖ ≤ 1) →
    ‖∑ i ∈ A, ∑ j ∈ B, a i*b j*K i j‖ ≤ S

theorem Formula.transport (f : Formula α β) (A : Finset α) (B : Finset β)
    {K : α → β → ℂ} {S : ℝ} (h : Bounded A B K S) :
    Bounded A B (fun i j => f.value i j*K i j) (f.cost*S) := by
  induction f generalizing K S with
  | atom c d hc hd =>
    intro a b ha hb
    have hh := h (fun i => a i*c i) (fun j => b j*d j)
      (fun i hi => (norm_mul ..).le.trans (mul_le_one₀ (ha i hi) (norm_nonneg _) (hc i)))
      (fun j hj => (norm_mul ..).le.trans (mul_le_one₀ (hb j hj) (norm_nonneg _) (hd j)))
    simpa only [Formula.value, Formula.cost,one_mul,mul_one,mul_assoc,mul_left_comm,mul_comm] using hh
  | scale r f ih =>
    intro a b ha hb
    have hh := ih h a b ha hb
    have he i j : a i*b j*(r*f.value i j*K i j) = (r:ℂ)*(a i*b j*(f.value i j*K i j)) := by ring
    have heq : (∑ i ∈ A, ∑ j ∈ B, a i*b j*((Formula.scale r f).value i j*K i j))
        = (r:ℂ)*(∑ i ∈ A, ∑ j ∈ B, a i*b j*(f.value i j*K i j)) := by
      simp only [Finset.mul_sum, Formula.value, he]
    rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    simpa only [Formula.cost,mul_assoc] using mul_le_mul_of_nonneg_left hh (abs_nonneg r)
  | add f g ihf ihg =>
    intro a b ha hb
    have hh₁ := ihf h a b ha hb
    have hh₂ := ihg h a b ha hb
    simp only [Formula.value,add_mul,mul_add,Finset.sum_add_distrib, Formula.cost]
    exact (norm_add_le ..).trans (by linarith only [hh₁,hh₂])
  | mul f g ihf ihg =>
    simpa only [Formula.value, Formula.cost, mul_assoc] using ihf (ihg h)

def unit : Formula α β :=
  .atom (fun _ => 1) (fun _ => 1) (fun _ => by simp) (fun _ => by simp)

def bitSign (n : ℕ) : ℂ := if n%2=0 then 1 else -1

theorem bitSign_norm (n : ℕ) : ‖bitSign n‖ ≤ 1 := by
  unfold bitSign; split <;> simp

def bitEq (f : α → ℕ) (g : β → ℕ) : Formula α β :=
  .scale (1/2) (.add unit (.atom (fun i => bitSign (f i)) (fun j => bitSign (g j))
    (fun _ => bitSign_norm _) (fun _ => bitSign_norm _)))

def bitDiff (f : α → ℕ) (g : β → ℕ) : Formula α β :=
  .scale (1/2) (.add
    (.atom (fun i => bitSign (f i)) (fun _ => 1) (fun _ => bitSign_norm _) (fun _ => by simp))
    (.atom (fun _ => 1) (fun j => -bitSign (g j)) (fun _ => by simp)
      (fun _ => by simpa using bitSign_norm _)))

def eqForm : ℕ → (α → ℕ) → (β → ℕ) → Formula α β
  | 0, _, _ => unit
  | k+1, f, g => .mul (eqForm k (fun i => f i/2) (fun j => g j/2)) (bitEq f g)

def signForm : ℕ → (α → ℕ) → (β → ℕ) → Formula α β
  | 0, _, _ => .scale 0 unit
  | k+1, f, g => .add (signForm k (fun i => f i/2) (fun j => g j/2))
      (.mul (eqForm k (fun i => f i/2) (fun j => g j/2)) (bitDiff f g))

private theorem eqForm_cost (k : ℕ) (f : α → ℕ) (g : β → ℕ) :
    (eqForm k f g).cost = 1 := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih => norm_num [eqForm, Formula.cost, unit, bitEq, ih]

private theorem signForm_cost (k : ℕ) (f : α → ℕ) (g : β → ℕ) :
    (signForm k f g).cost = k := by
  induction k generalizing f g with
  | zero => norm_num [signForm,Formula.cost,unit]
  | succ k ih => norm_num [signForm,Formula.cost,unit,bitDiff,eqForm_cost,ih]

private theorem bits_eq {u v : ℕ} (h : u/2=v/2) :
    (u=v) ↔ (u%2=v%2) := by omega

private def sgn (u v : ℕ) : ℂ := if u<v then 1 else if v<u then -1 else 0

private theorem eqForm_value (k : ℕ) (f : α → ℕ) (g : β → ℕ) (i : α) (j : β)
    (hf : f i < 2^k) (hg : g j < 2^k) :
    (eqForm k f g).value i j = if f i = g j then 1 else 0 := by
  induction k generalizing f g with
  | zero =>
    have h : f i=g j := by simp only [pow_zero] at hf hg; omega
    simp [eqForm,unit,Formula.value,h]
  | succ k ih =>
    rw [pow_succ] at hf hg
    have e := ih (fun i => f i/2) (fun j => g j/2) (by omega) (by omega)
    simp only [eqForm, Formula.value,e]
    by_cases hd : f i/2=g j/2
    · rw [if_pos hd]
      simp only [bits_eq hd]
      by_cases h₁ : f i%2=0 <;> by_cases h₂ : g j%2=0 <;>
        simp [bitEq,unit,Formula.value,bitSign,h₁,h₂]
      all_goals try split
      all_goals norm_num <;> omega
    · have hn : f i ≠ g j := fun h => hd (h ▸ rfl)
      simp [hd,hn]

private theorem signForm_value (k : ℕ) (f : α → ℕ) (g : β → ℕ) (i : α) (j : β)
    (hf : f i < 2^k) (hg : g j < 2^k) : (signForm k f g).value i j = sgn (f i) (g j) := by
  induction k generalizing f g with
  | zero =>
    have h : f i=g j := by simp only [pow_zero] at hf hg; omega
    simp [signForm,Formula.value,sgn,h]
  | succ k ih =>
    rw [pow_succ] at hf hg
    have h₁ : f i/2 < 2^k := by omega
    have h₂ : g j/2 < 2^k := by omega
    simp only [signForm,Formula.value, ih (fun i => f i/2) (fun j => g j/2) h₁ h₂,eqForm_value k (fun i => f i/2) (fun j => g j/2) i j h₁ h₂]
    rcases lt_trichotomy (f i/2) (g j/2) with hl | he | hr
    · have ht : f i<g j := by omega
      simp [sgn,hl,hl.ne,ht]
    · simp only [he,if_pos,sgn,lt_self_iff_false, if_false,zero_add,one_mul]
      unfold bitDiff bitSign
      simp only [Formula.value]
      split_ifs <;> norm_num <;> omega
    · have ht : g j<f i := by omega
      simp [sgn,hr.not_gt,hr,hr.ne',ht.not_gt,ht]

/-- A strict comparison of two k-bit ranks, with cost 1+k/2. -/
def lessForm (k : ℕ) (f : α → ℕ) (g : β → ℕ) : Formula α β :=
  .scale (1/2) (.add unit (.add (signForm k f g) (.scale (-1) (eqForm k f g))))

theorem lessForm_cost (k : ℕ) (f : α → ℕ) (g : β → ℕ) :
    (lessForm k f g).cost = 1+(k:ℝ)/2 := by
  norm_num [lessForm,Formula.cost,signForm_cost,eqForm_cost,unit]; ring

theorem lessForm_value (k : ℕ) (f : α → ℕ) (g : β → ℕ) (i : α) (j : β)
    (hf : f i < 2^k) (hg : g j < 2^k) :
    (lessForm k f g).value i j = if f i < g j then 1 else 0 := by
  simp only [lessForm,Formula.value,signForm_value k f g i j hf hg,eqForm_value k f g i j hf hg,
    unit,sgn]
  split_ifs <;> norm_num <;> omega

/-- The accepted keys on the first axis form an initial segment, whose
endpoint may depend arbitrarily on the second axis. Both strict and closed
thresholds are represented, including ties. -/
structure Cut (α β : Type*) where
  key : α → ℝ
  accepts : ℝ → β → Prop
  down : ∀ {x y j}, x ≤ y → accepts y j → accepts x j

def Cut.mask (c : Cut α β) (i : α) (j : β) : ℂ := by
  classical
  exact if c.accepts (c.key i) j then 1 else 0

theorem Cut.separate (c : Cut α β) (A : Finset α) :
    ∃ f : Formula α β, f.cost = 1+((A.card.log2+1:ℕ):ℝ)/2 ∧
      ∀ i ∈ A, ∀ j, f.value i j = c.mask i j := by
  classical
  let V := A.image c.key
  let lo i := (V.filter (fun t => t<c.key i)).card
  let hi j := (V.filter (fun t => c.accepts t j)).card
  let k := A.card.log2+1
  have hV : V.card ≤ A.card := Finset.card_image_le
  have hsize : V.card < 2^k := hV.trans_lt Nat.lt_log2_self
  have li i : lo i < 2^k := (Finset.card_filter_le ..).trans_lt hsize
  have uj j : hi j < 2^k := (Finset.card_filter_le ..).trans_lt hsize
  refine ⟨lessForm k lo hi,lessForm_cost ..,?_⟩
  intro i hiA j
  rw [lessForm_value _ _ _ _ _ (li i) (uj j)]
  unfold Cut.mask
  by_cases ht : c.accepts (c.key i) j
  · have hsub : V.filter (fun t => t<c.key i) ⊆ V.filter (fun t => c.accepts t j) := by
      intro t hm
      obtain ⟨htV,hlt⟩ := Finset.mem_filter.mp hm
      exact Finset.mem_filter.mpr ⟨htV,c.down hlt.le ht⟩
    have hlt : lo i < hi j := Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).mpr
      ⟨c.key i,Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem c.key hiA,ht⟩,by simp⟩)
    simp [ht,hlt]
  · have hsub : V.filter (fun t => c.accepts t j) ⊆ V.filter (fun t => t<c.key i) := by
      intro t hm
      obtain ⟨htV,hacc⟩ := Finset.mem_filter.mp hm
      exact Finset.mem_filter.mpr ⟨htV,lt_of_not_ge (fun h => ht (c.down h hacc))⟩
    have hle : hi j ≤ lo i := Finset.card_le_card hsub
    simp [ht,hle.not_gt]

private theorem bounded_congr {A : Finset α} {B : Finset β} {K T : α → β → ℂ} {S : ℝ}
    (h : Bounded A B K S) (ht : ∀ i ∈ A, ∀ j ∈ B, K i j = T i j) : Bounded A B T S := by
  intro a b ha hb
  have heq : (∑ i ∈ A, ∑ j ∈ B, a i*b j*T i j) = ∑ i ∈ A, ∑ j ∈ B, a i*b j*K i j := by
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    rw [ht i hi j hj]
  rw [heq]; exact h a b ha hb

/-- The paper's allowance per comparison, with ranks compressed along the
m-axis. exp((alpha+u)*log X) bounds the number of rows of that axis. -/
theorem cut_cost_sharp (M : ℕ) {X : ℝ} (hX : 1 ≤ X) (hlog : 8900 ≤ Real.log X)
    (hM : (M:ℝ) ≤ X^(2*(0.55-14/29)+0.124:ℝ)) :
    1+((M.log2+1:ℕ):ℝ)/2 ≤ 0.19*Real.log X := by
  by_cases hz : M=0
  · subst M; norm_num; linarith
  have hx : 0<X := by linarith
  have hn : (0:ℝ)<M := by exact_mod_cast Nat.pos_of_ne_zero hz
  have hlo : (2:ℝ)^M.log2 ≤ M := by exact_mod_cast Nat.log2_self_le hz
  have hl := Real.log_le_log (by positivity) hlo
  rw [Real.log_pow] at hl
  have hm := Real.log_le_log hn hM
  rw [Real.log_rpow hx] at hm
  have h₆ : (0.693:ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  push_cast
  linarith only [hl,hm,mul_le_mul_of_nonneg_left h₆ (Nat.cast_nonneg M.log2),hlog]

theorem cut_cost (M : ℕ) {X : ℝ} (hX : 1 ≤ X) (hlog : 8900 ≤ Real.log X)
    (hM : (M:ℝ) ≤ X^(2*(0.55-14/29)+0.124:ℝ)) :
    1+((M.log2+1:ℕ):ℝ)/2 ≤ 0.27*Real.log X :=
  (cut_cost_sharp M hX hlog hM).trans (by linarith)

def masks (cs : List (Cut α β)) (i : α) (j : β) : ℂ := (cs.map (fun c => c.mask i j)).prod

/-- Multiplication by any list of real-valued order comparisons. -/
theorem Bounded.cuts {A : Finset α} {B : Finset β} {K : α → β → ℂ} {U S : ℝ}
    (h : Bounded A B K S) (hS : 0 ≤ S) (hU : 0 ≤ U)
    (hcost : 1+((A.card.log2+1:ℕ):ℝ)/2 ≤ U) (cs : List (Cut α β)) :
    Bounded A B (fun i j => masks cs i j*K i j) (U^cs.length*S) := by
  induction cs with
  | nil => simpa only [masks,List.map_nil,List.prod_nil,one_mul,List.length_nil,pow_zero] using h
  | cons c cs ih =>
    obtain ⟨f,hf,hval⟩ := c.separate A
    have hF := f.transport A B ih
    have hc : f.cost*(U^cs.length*S) ≤ U^(cs.length+1)*S := by
      rw [hf,pow_succ]
      nlinarith only [mul_le_mul_of_nonneg_right hcost (show 0 ≤ U^cs.length*S by positivity)]
    have hh := bounded_congr hF (T := fun i j => masks (c::cs) i j*K i j) (by
      intro i hi j _
      simp only [masks,List.map_cons,List.prod_cons, hval i hi j, mul_assoc])
    exact fun a b ha hb => (hh a b ha hb).trans hc

/-- Genuine geometric divisor discrepancy, after any five or fewer cross-axis
comparisons of the kind used in the Rosser partition. -/
theorem nested_floor_with_cuts_sharp {M L e : ℕ} {X u v : ℝ}
    (hM : 0 < M) (hL : 0 < L) (hX : 1 ≤ X) (hlog : 8900 ≤ Real.log X) (he : 1 ≤ e)
    (hecap : (e:ℝ) ≤ X^(0.009:ℝ))
    (hbal : ((M:ℝ)*L)*(max M L:ℕ) ≤ (X^(14/29:ℝ))^2)
    (hcap : (M:ℝ)*L ≤ X^(0.55:ℝ))
    (hprod : ((M:ℝ)*L)*M ≤ X^(4*(2*(0.55-14/29))/3+0.55:ℝ))
    (hshort : (M:ℝ) ≤ X^(2*(0.55-14/29)+0.124:ℝ))
    (hu : X/2 ≤ u ∧ u ≤ 2*X) (hv : X/2 ≤ v ∧ v ≤ 2*X)
    (cs : List (Cut ℕ ℕ)) (hc : cs.length ≤ 5) :
    Bounded (Finset.Ico M (2*M)) (Finset.Ico L (2*L))
      (fun m l => masks cs m l*(Bilinear.remainder u v (e*m*l):ℂ))
      ((0.19*Real.log X)^5*(100*(1+Real.log X)*X^(14/29:ℝ))) := by
  have hraw := Bilinear.nested_floor_rectangle hM hL hX hlog he hecap hbal hcap hprod hu hv
  have hB : Bounded (Finset.Ico M (2*M)) (Finset.Ico L (2*L))
      (fun m l => (Bilinear.remainder u v (e*m*l):ℂ)) (100*(1+Real.log X)*X^(14/29:ℝ)) :=
    fun a b ha hb => hraw a b ha hb
  have hs : 0 ≤ 100*(1+Real.log X)*X^(14/29:ℝ) := by
    have : 0 ≤ Real.log X := by linarith
    positivity
  have h1 : 1 ≤ 0.19*Real.log X := by linarith
  have hh := hB.cuts hs (zero_le_one.trans h1) (by
    simpa only [Nat.card_Ico, two_mul, Nat.add_sub_cancel_left] using cut_cost_sharp M hX hlog hshort) cs
  exact fun a b ha hb => (hh a b ha hb).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1 hc) hs)

theorem nested_floor_with_cuts {M L e : ℕ} {X u v : ℝ}
    (hM : 0 < M) (hL : 0 < L) (hX : 1 ≤ X) (hlog : 8900 ≤ Real.log X) (he : 1 ≤ e)
    (hecap : (e:ℝ) ≤ X^(0.009:ℝ))
    (hbal : ((M:ℝ)*L)*(max M L:ℕ) ≤ (X^(14/29:ℝ))^2)
    (hcap : (M:ℝ)*L ≤ X^(0.55:ℝ))
    (hprod : ((M:ℝ)*L)*M ≤ X^(4*(2*(0.55-14/29))/3+0.55:ℝ))
    (hshort : (M:ℝ) ≤ X^(2*(0.55-14/29)+0.124:ℝ))
    (hu : X/2 ≤ u ∧ u ≤ 2*X) (hv : X/2 ≤ v ∧ v ≤ 2*X)
    (cs : List (Cut ℕ ℕ)) (hc : cs.length ≤ 5) :
    Bounded (Finset.Ico M (2*M)) (Finset.Ico L (2*L))
      (fun m l => masks cs m l*(Bilinear.remainder u v (e*m*l):ℂ))
      ((0.27*Real.log X)^5*(100*(1+Real.log X)*X^(14/29:ℝ))) := by
  have h := nested_floor_with_cuts_sharp hM hL hX hlog he hecap hbal hcap hprod hshort hu hv cs hc
  have hp : 0 ≤ Real.log X := Real.log_nonneg hX
  exact fun a b ha hb => (h a b ha hb).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (by linarith) 5) (by positivity))

end
end LegendreP2.Comparison
