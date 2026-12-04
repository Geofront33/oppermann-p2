module

public import LegendreP2.Joint
public import LegendreP2.WindowMass

@[expose] public section

namespace LegendreP2.JointMass

open Joint
noncomputable section

/-- A sum over actual multiples in the square interval. The weight may be signed. -/
def multiples (n d : ℕ) (f : ℕ → ℝ) :=
  ∑ m ∈ WindowMass.interval n, if d ∣ m then f m else 0

/-- Multiplying the old weight by a subset count is exactly the sum of the
    old weights at the product moduli used by the finite sieve. -/
theorem subset_layer (n d j : ℕ) (B : Finset ℕ) (f : ℕ → ℝ)
    (hcop : ∀ p ∈ B, d.Coprime p) :
    multiples n d (fun m => (primeSubsetCount B m j : ℝ)*f m) =
    ∑ T ∈ B.powersetCard j, multiples n (d*∏ p ∈ T,p) f := by
  classical
  unfold multiples
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  have eqv (T : Finset ℕ) (hT : T ∈ B.powersetCard j) :
      (d * ∏ p ∈ T,p) ∣ m ↔ d ∣ m ∧ (∏ p ∈ T,p) ∣ m := by
    have hc : d.Coprime (∏ p ∈ T,p) :=
      Nat.coprime_prod_right_iff.mpr (fun p hp => hcop p ((Finset.mem_powersetCard.mp hT).1 hp))
    exact ⟨fun h => ⟨(dvd_mul_right d _).trans h, (dvd_mul_left _ d).trans h⟩,
      fun h => hc.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  by_cases hd : d ∣ m
  · simp only [if_pos hd, primeSubsetCount, Finset.natCast_card_filter, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro T hT
    by_cases h : (∏ p ∈ T,p) ∣ m <;> simp [eqv T hT, h, hd]
  · rw [if_neg hd]
    symm
    exact Finset.sum_eq_zero (fun T ht => if_neg (fun h => hd ((eqv T ht).mp h).1))

def layer (n d : ℕ) (B : Finset ℕ) (j : ℕ) (f : ℕ → ℝ) :=
  ∑ T ∈ B.powersetCard j, multiples n (d*∏ p ∈ T,p) f

/-- The signed truncation after summing with the window weights. The right
    side consists entirely of old-state sums at actual product moduli. -/
theorem compensated_sum {n d M j : ℕ} {P B : Finset ℕ} (weight w : ℕ → ℝ) (a b : ℝ)
    (hdis : Disjoint P B) (hw : ∀ p ∈ P, 0 ≤ w p) (hb : 0 ≤ b)
    (hscore : ∀ p ∈ B, w p = b) (hprime : ∀ p ∈ B, p.Prime)
    (hcop : ∀ p ∈ B, d.Coprime p)
    (hweight : ∀ m ∈ WindowMass.interval n, 0 ≤ weight m) (hM : 0 < M)
    (hK : ∀ m ∈ WindowMass.interval n, d ∣ m → (hits B m).card ≤ M) :
    let old (z : ℝ) := fun m => weight m * actual P w m z
    let a' := a-(j+1:ℕ)*b
    let r := ((j+1:ℕ):ℝ)/M
    let residual := fun m => -r*old a' m +
      (1-r)*max 0 (-a')*weight m*(if (hits P m).card=0 then 1 else 0)
    multiples n d (fun m => (-1:ℝ)^j * weight m * actual (P∪B) w m a) ≤
      (∑ i ∈ Finset.range (j+1), (-1:ℝ)^j * (-1:ℝ)^i * layer n d B i (old (a-i*b))) +
        layer n d B (j+1) residual := by
  classical
  dsimp only
  simp only [layer, ←subset_layer n d _ B _ hcop]
  unfold multiples
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro m hm
  by_cases hd : d ∣ m
  · simp only [if_pos hd]
    have h := mul_le_mul_of_nonneg_left
      (actual_compensated hdis m w hw a b hb hscore hprime M j hM (hK m hm hd)) (hweight m hm)
    convert h using 1
    · ring
    · simp only [mul_add, Finset.mul_sum]
      apply congrArg₂ (·+·)
      · apply Finset.sum_congr rfl; intro i _; ring
      · ring
  · simp [hd]

end
end LegendreP2.JointMass
