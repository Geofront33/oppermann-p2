import OppermannP2.Analytic.D9TerminalSpatialCertificate

/-! Uniform early and late budgets for the integer height factors. -/

namespace OppermannP2.D9Terminal

open Finset BrunBudget
open private heightResidue from OppermannP2.Analytic.D9TerminalSpatialCertificate

private theorem ceilDiv_le_word {x d w : ℕ} (hd : 0<d) (h : x ≤ w*d) :
    ceilDiv x d ≤ w := by
  unfold ceilDiv
  apply Nat.lt_succ_iff.mp
  apply (Nat.div_lt_iff_lt_mul hd).mpr
  rw [Nat.succ_mul]
  omega

private theorem residue_unit : ∀ r : Fin 8, heightResidue r.val ≤ unit := by decide +kernel

private theorem residue_late :
    ∀ r : Fin 8, 4 ≤ r.val → heightResidue r.val ≤ 388736063997*8 := by decide +kernel

theorem heightWord_le_unit (d : ℕ) : heightWord d ≤ unit := by
  unfold heightWord scaleWord
  rw [Nat.mul_one]
  have den : 0 < (2:ℕ)^(3*(d/8)) := by positivity
  apply ceilDiv_le_word den
  exact (residue_unit ⟨d%8,Nat.mod_lt _ (by decide)⟩).trans (Nat.le_mul_of_pos_right _ den)

theorem heightWord_le_twelve {d : ℕ} (hd : 12 ≤ d) :
    heightWord d ≤ 388736063997 := by
  unfold heightWord scaleWord
  rw [Nat.mul_one]
  apply ceilDiv_le_word (by positivity)
  let r : Fin 8 := ⟨d%8,Nat.mod_lt _ (by decide)⟩
  by_cases higher : 2 ≤ d/8
  · have pow : 64 ≤ (2:ℕ)^(3*(d/8)) :=
      (show (64:ℕ)=2^6 by decide) ▸ Nat.pow_le_pow_right (by decide) (by omega)
    exact (residue_unit r).trans ((by decide : unit ≤ 388736063997*64).trans
      (Nat.mul_le_mul_left 388736063997 pow))
  · have quot : d/8 = 1 := by omega
    rw [quot,show (2:ℕ)^ (3*1)=8 by decide]
    exact residue_late r (by dsimp [r]; omega)

private theorem productWord_mono_left {p q : ℕ} (hp : p ≤ q) (r : ℕ) :
    productWord p r ≤ productWord q r := by
  unfold productWord ceilDiv
  exact Nat.div_le_div_right (Nat.sub_le_sub_right
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ hp) _) _)

theorem SpatialCertificate.sum_wordAt_of_factor {a : Anchor} (cert : SpatialCertificate a)
    {H w : ℕ} (factor : heightWord (H-a.height) ≤ w) :
    ∑ i∈a.bits, cert.wordAt H i ≤ productWord w cert.total+a.bits.card :=
  (cert.sum_wordAt H).trans (Nat.add_le_add_right (productWord_mono_left factor _) _)

#print axioms heightWord_le_twelve
#print axioms SpatialCertificate.sum_wordAt_of_factor

end OppermannP2.D9Terminal
