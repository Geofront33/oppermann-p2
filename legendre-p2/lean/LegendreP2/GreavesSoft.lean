module

public import LegendreP2.GreavesWeight
public import LegendreP2.PreSieve

@[expose] public section

namespace LegendreP2.Greaves
open Finset FiniteSieve FiniteTriangle BlockSieve
noncomputable section

/-- Product contributed by a single softened prime block at an actual integer. -/
def softFactor (B : Finset ℕ) (α : ℝ) (m : ℕ) := (1-α)^(B.filter (·∣m)).card

/-- Shared hard or soft weights may already have been applied before this block. -/
def softMass (n d : ℕ) (w : ℕ→ℝ) := (d:ℝ)/H n * JointMass.multiples n d w
def WeightedSound (Q n top : ℕ) (P : Finset ℕ) (w : ℕ→ℝ) (t : Table) : Prop :=
  ∀ d s : ℕ, 0<d → s≤top → d^128≤2^s → (∀p∈P, d.Coprime p) →
    ∀ u : Bool, (Q:ℝ)*sign u * softMass n d w ≤ (t.atSign u s:ℝ)

theorem hard_start {Q n top : ℕ} {P : Finset ℕ} {tb : Table} (h : Sound Q n top P tb) :
    WeightedSound Q n top P (oldWeight n P) tb := h

private theorem flip_eq (u : Bool) (i : ℕ) : sign (flip u i)=sign u * (-1:ℝ)^i := by
  by_cases h : Even i
  · simp [FiniteSieve.flip,h,h.neg_one_pow]
  · cases u <;> simp [FiniteSieve.flip,sign,h,(Nat.not_even_iff_odd.mp h).neg_one_pow]

private theorem signedBin (u : Bool) (j K : ℕ) (h : u=decide (Even j) ∨ K≤j) :
    sign u*(if K=0 then 1 else 0) ≤ ∑ i∈range (j+1), sign (flip u i)*(K.choose i:ℝ) := by
  simp_rw [flip_eq, mul_assoc, ←mul_sum]
  cases K with
  | zero => simp [sum_range_succ']
  | succ k =>
    have e : (∑ i∈range (j+1),(-1:ℝ)^i*((k+1).choose i:ℝ))=(-1:ℝ)^j*k.choose j := by
      exact_mod_cast (Int.alternating_sum_range_choose_eq_choose (n:=k) (m:=j))
    simp only [Nat.succ_ne_zero,if_false,mul_zero,e]
    rcases h with p|p
    · subst u
      by_cases ev : Even j
      · simp [sign,ev,ev.neg_one_pow]
      · simp [sign,ev,(Nat.not_even_iff_odd.mp ev).neg_one_pow]
    · simp [Nat.choose_eq_zero_of_lt (by omega : k<j)]

/-- Pointwise Bonferroni for (1−α)^K. The exact-block option works also
when the selected subset in the independent thinning has smaller cardinality. -/
theorem soft_truncation (B : Finset ℕ) (m j : ℕ) {α : ℝ} (ha : 0≤α) (ha1 : α≤1)
    (hp : ∀ p∈B,p.Prime) (u : Bool) (hj : u=decide (Even j) ∨ B.card≤j) :
    sign u*softFactor B α m ≤
      ∑ i∈range (j+1), sign (flip u i)*α^i*(primeSubsetCount B m i:ℝ) := by
  classical
  let S := B.filter (·∣m)
  let M := PreSieve.mass S (w:=fun _ => α)
  have nn (T : Finset ℕ) (ht : T∈S.powerset) : 0≤M T := by
    dsimp [M,PreSieve.mass]
    positivity
  have h := sum_le_sum (s:=S.powerset) (fun T ht => mul_le_mul_of_nonneg_left
    (signedBin u j T.card (hj.imp_right fun h =>
      ((card_le_card (mem_powerset.mp ht)).trans (card_filter_le _ _)).trans h)) (nn T ht))
  calc
    _ = ∑ T∈S.powerset, M T*(sign u*(if T.card=0 then 1 else 0)) := by
      simp [M,PreSieve.mass,softFactor,S,mul_comm]
    _ ≤ _ := h
    _ = ∑ i∈range (j+1), sign (flip u i)*
          PreSieve.expect S (fun _ => α) (fun T => (T.card.choose i:ℝ)) := by
      simp only [mul_sum,PreSieve.expect]
      rw [sum_comm]
      apply sum_congr rfl; intro i _
      apply sum_congr rfl; intro T _
      dsimp [M]; ring
    _ = _ := by
      apply sum_congr rfl
      intro i _
      rw [PreSieve.choose_expect, primeSubsetCount_eq_choose B m i hp]
      have ep : Elementary.e S (fun _ => α) i=(S.card.choose i:ℝ)*α^i := by
        unfold Elementary.e
        calc
          _ = ∑ _U∈S.powersetCard i, α^i := by
            apply sum_congr rfl; intro U hU; simp [(mem_powersetCard.mp hU).2]
          _ = _ := by simp [nsmul_eq_mul]
      rw [ep]; dsimp [S]; ring

theorem weighted_truncation (n d j : ℕ) (B : Finset ℕ) (w : ℕ→ℝ) (hw : ∀m, 0≤w m)
    {α : ℝ} (ha : 0≤α) (ha1 : α≤1) (hp : ∀ p∈B,p.Prime) (cop : ∀p∈B,d.Coprime p)
    (u : Bool) (hj : u=decide (Even j) ∨ B.card≤j) :
    sign u*softMass n d (fun m => w m*softFactor B α m) ≤ (d:ℝ)/H n*
      ∑ i∈range (j+1), sign (flip u i)*α^i*JointMass.layer n d B i w := by
  rw [softMass,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by unfold H; positivity)
  simp only [JointMass.layer,←JointMass.subset_layer n d _ B w cop]
  simp only [JointMass.multiples,mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro m _
  by_cases hd : d∣m
  · simp only [if_pos hd]
    have h := mul_le_mul_of_nonneg_right (soft_truncation B m j ha ha1 hp u hj) (hw m)
    rw [sum_mul] at h
    simpa only [mul_assoc,mul_left_comm,mul_comm] using h
  · simp [hd]

/-- The two successive integer roundings in soften(), including an outward
rounded power for every degree. -/
def powers (Q num den : ℕ) : ℕ→ℕ×ℕ
  | 0 => (Q,Q)
  | j+1 => let a := powers Q num den j
           (a.1*num/den, Elementary.up (a.2*num) den)

def soften (Q num den : ℕ) (b : Group) : Group where
  score := b.score
  size := b.size
  low j := if j=0 then b.low j else b.low j*(powers Q num den j).1/Q
  high j := if j=0 then b.high j else Elementary.up (b.high j*(powers Q num den j).2) Q

private theorem floor_down (a b : ℕ) (hb : 0<b) : ((a/b:ℕ):ℝ) ≤ (a:ℝ)/b := by
  apply (le_div_iff₀ (by exact_mod_cast hb)).mpr
  exact_mod_cast Nat.div_mul_le_self a b

theorem powers_enclose (Q num den : ℕ) (hd : 0<den) (j : ℕ) :
    ((powers Q num den j).1:ℝ) ≤ Q*((num:ℝ)/den)^j ∧
    Q*((num:ℝ)/den)^j ≤ (powers Q num den j).2 := by
  induction j with
  | zero => simp [powers]
  | succ j ih =>
    have hα : 0≤(num:ℝ)/den := by positivity
    obtain ⟨lo,hi⟩ := ih
    have fl := floor_down ((powers Q num den j).1*num) den hd
    have ce := up_real ((powers Q num den j).2*num) den hd
    push_cast at fl ce
    simp only [powers, pow_succ]
    constructor
    · calc
        _ ≤ _ := fl
        _ = _ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right lo hα
        _ = _ := by ring
    · calc
        _ = (Q*((num:ℝ)/den)^j)*((num:ℝ)/den) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hi hα
        _ = _ := by ring
        _ ≤ _ := ce

theorem soften_enclose {Q num den : ℕ} (hQ : 0<Q) (hd : 0<den) (b : Group) (i : ℕ) {v : ℝ}
    (hv : 0≤v) (lo : (b.low i:ℝ)≤Q*v) (hi : Q*v≤b.high i) :
    ((soften Q num den b).low i:ℝ) ≤ Q*(((num:ℝ)/den)^i*v) ∧
    Q*(((num:ℝ)/den)^i*v) ≤ (soften Q num den b).high i := by
  by_cases iz : i=0
  · subst i; simpa [soften] using And.intro lo hi
  obtain ⟨pl,pu⟩ := powers_enclose Q num den hd i
  have l := mul_le_mul lo pl (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hv)
  have h := mul_le_mul hi pu (by positivity : 0≤(Q:ℝ)*((num:ℝ)/den)^i) (Nat.cast_nonneg _)
  have fl := floor_down (b.low i*(powers Q num den i).1) Q hQ
  have ce := up_real (b.high i*(powers Q num den i).2) Q hQ
  push_cast at fl ce
  have qp : 0<(Q:ℝ) := by exact_mod_cast hQ
  simp only [soften,if_neg iz]
  constructor
  · exact fl.trans ((div_le_iff₀ qp).mpr (by linarith only [l]))
  · exact ((le_div_iff₀ qp).mpr (by linarith only [h])).trans ce

end
end LegendreP2.Greaves
