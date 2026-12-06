import OppermannP2.Analytic.ScoreSieveShiftedHarmonic

/-! One height-independent enclosure of the marked sensitivity. It uses
the same reciprocal prime estimate throughout the three analytic bands. -/

namespace OppermannP2.ScoreSieveShiftSensitivity

open Finset Real LegendreP2 TentTailCount ScoreSieveLevels
open ScoreSieveShiftedHarmonic (maxShift sensitivity)
open ScoreSieveMarked (ordinaryHeight lastHeight grossHeight spatialHeight richert)
open ScoreSievePhysical (markedPrimes mem_markedPrimes)

noncomputable section

private def leftEdge (k : Fin 3) : ℚ := if k.val=0 then 31/250 else if k.val=1 then 89/500 else 241/580
private def rightEdge (k : Fin 3) : ℚ := if k.val=0 then 89/500 else if k.val=1 then 241/580 else 125/263

private def mesh (k : Fin 3) (i : ℕ) : ℚ :=
  leftEdge k + (rightEdge k-leftEdge k)*i/64

private def envelope (a b : ℝ) : ℝ :=
  ordinaryHeight*(1-richert*a)*(1+(max 0 (markedExponent a/ordinaryHeight-3))^2/4) /
    (markedExponent b*(markedExponent b-maxShift))

private def rationalDepth (a : ℚ) : ℚ := min (11/20-a) (2*(14/29-a))

private def rationalCharge (a b : ℚ) : ℚ :=
  ((31/250)*(1-(263/125)*a)*(1+(max 0 (rationalDepth a/(31/250)-3))^2/4) /
    (rationalDepth b*(rationalDepth b-1/1000))) * ((b-a)/a + 5/(a*1000)^3)

private theorem cast_charge (a b : ℚ) :
    (rationalCharge a b:ℝ) = envelope a b * (((b:ℝ)-a)/a + 5/((a:ℝ)*1000)^3) := by
  unfold rationalCharge envelope rationalDepth markedExponent
  push_cast [Rat.cast_min, Rat.cast_max]
  norm_num

set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
private theorem rational_budget :
    (∑ k : Fin 3, ∑ i : Fin 64, rationalCharge (mesh k i) (mesh k ((i:ℕ)+1))) ≤ 1.028 := by
  decide +kernel

private theorem mesh_bounds (k : Fin 3) :
    ∀ i ≤ 64, ordinaryHeight ≤ (mesh k i:ℝ) ∧
      (mesh k i:ℝ) ≤ lastHeight := by
  intro i hi
  have hiR : (i:ℝ) ≤ 64 := by exact_mod_cast hi
  have i0 : 0 ≤ (i:ℝ) := by positivity
  fin_cases k <;> simp only [mesh, leftEdge, rightEdge] <;> push_cast <;>
    norm_num <;> constructor <;> linarith only [hiR,i0]

private theorem mesh_mono (k : Fin 3) : Monotone (fun i : ℕ => (mesh k i:ℝ)) := by
  intro i j hij
  have order : (i:ℝ) ≤ j := by exact_mod_cast hij
  fin_cases k <;> simp only [mesh,leftEdge,rightEdge] <;> push_cast <;>
    norm_num <;> linarith only [order]

private theorem mesh_cover {e : ℕ → ℝ} {i : ℕ} (hi : 0 < i) {t : ℝ}
    (below : e 0 ≤ t) (above : t ≤ e i) :
    ∃ j < i, e j ≤ t ∧ t ≤ e (j+1) := by
  induction i with
  | zero => omega
  | succ n ih =>
    rcases le_or_gt (e n) t with hn | hn
    · exact ⟨n, by omega, hn, above⟩
    · by_cases nz : 0 < n
      · obtain ⟨j, hj, hlow, hhi⟩ := ih nz hn.le
        exact ⟨j, by omega, hlow, hhi⟩
      · exact False.elim (hn.not_ge (by simpa [show n = 0 by omega] using below))

private theorem cover {t : ℝ} (lo : ordinaryHeight ≤ t) (hi : t ≤ lastHeight) :
    ∃ k : Fin 3, ∃ i : Fin 64, (mesh k i:ℝ) ≤ t ∧ t ≤ (mesh k ((i:ℕ)+1):ℝ) := by
  have within (k : Fin 3) (low : (leftEdge k:ℝ) ≤ t) (high : t ≤ (rightEdge k:ℝ)) :
      ∃ i : Fin 64, (mesh k i:ℝ) ≤ t ∧ t ≤ (mesh k ((i:ℕ)+1):ℝ) := by
    have a : (mesh k 0:ℝ) = leftEdge k := by simp [mesh]
    have b : (mesh k 64:ℝ) = rightEdge k := by
      unfold mesh
      push_cast
      ring
    obtain ⟨i, ilt, h⟩ := mesh_cover (e := fun i => (mesh k i:ℝ)) (i := 64)
      (by decide) (a.symm ▸ low) (b.symm ▸ high)
    exact ⟨⟨i, ilt⟩, h⟩
  rcases le_or_gt t (89/500:ℝ) with h₁ | h₁
  · exact ⟨0, within 0 (by simpa [leftEdge] using lo) (by simpa [rightEdge] using h₁)⟩
  rcases le_or_gt t (241/580:ℝ) with h₂ | h₂
  · exact ⟨1, within 1 (by simpa [leftEdge] using h₁.le) (by simpa [rightEdge] using h₂)⟩
  · exact ⟨2, within 2 (by simpa [leftEdge] using h₂.le) (by simpa [rightEdge] using hi)⟩

private theorem depth_pos {t : ℝ} (hi : t ≤ lastHeight) :
    maxShift < markedExponent t := by
  apply lt_min <;> norm_num at hi ⊢ <;> linarith only [hi]

private theorem depth_antitone : Antitone markedExponent := by
  intro x y h
  exact min_le_min (sub_le_sub_left h _) (mul_le_mul_of_nonneg_left (sub_le_sub_left h _) (by norm_num))

private theorem sensitivity_nonneg {t : ℝ} (hi : t ≤ lastHeight) : 0 ≤ sensitivity t := by
  have d := depth_pos hi
  have dn : 0 < markedExponent t := (by norm_num : (0:ℝ) < maxShift).trans d
  have w : 0 ≤ 1-richert*t := by norm_num at hi ⊢; linarith only [hi]
  have e : ScoreSieveMarked.level t = markedExponent t/ordinaryHeight := rfl
  unfold sensitivity ScoreSieveMarked.weight
  rw [e]
  positivity

private theorem cell_envelope {a b t : ℝ} (low : a ≤ t) (tb : t ≤ b) (hi : b ≤ lastHeight) :
    sensitivity t ≤ envelope a b := by
  let numer (z : ℝ) := ordinaryHeight*(1-richert*z)*(1+(max 0 (markedExponent z/ordinaryHeight-3))^2/4)
  let denom (z : ℝ) := markedExponent z*(markedExponent z-maxShift)
  have dp (z : ℝ) (hz : z ≤ lastHeight) : 0 < denom z := by
    have d := depth_pos hz
    unfold denom
    exact mul_pos ((by norm_num : (0:ℝ) < maxShift).trans d) (sub_pos.mpr d)
  have wt (z : ℝ) (hz : z ≤ lastHeight) : 0 ≤ 1-richert*z := by
    norm_num at hz ⊢
    linarith only [hz]
  have tpos := dp t (tb.trans hi)
  have bpos := dp b hi
  have apos := dp a (low.trans (tb.trans hi))
  have ident : sensitivity t = numer t/denom t := by
    unfold sensitivity ScoreSieveMarked.weight numer denom
    rw [show ScoreSieveMarked.level t = markedExponent t/ordinaryHeight by rfl]
    have d := depth_pos (tb.trans hi)
    have nz : markedExponent t ≠ 0 := ((by norm_num : (0:ℝ) < maxShift).trans d).ne'
    have nz' := (sub_pos.mpr d).ne'
    field_simp [nz,nz']
  have bn : markedExponent b ≤ markedExponent t := depth_antitone tb
  have an : markedExponent t ≤ markedExponent a := depth_antitone low
  have dlow : denom b ≤ denom t := by
    unfold denom
    exact mul_le_mul bn (sub_le_sub_right bn maxShift)
      (sub_nonneg.mpr (depth_pos hi).le)
      ((by norm_num : (0:ℝ) < maxShift).trans (depth_pos (tb.trans hi))).le
  have dcmp : markedExponent t/ordinaryHeight-3 ≤ markedExponent a/ordinaryHeight-3 :=
    sub_le_sub_right (div_le_div_of_nonneg_right an (by norm_num)) 3
  have numle : numer t ≤ numer a := by
    unfold numer
    have lin : 1-richert*t ≤ 1-richert*a :=
      sub_le_sub_left (mul_le_mul_of_nonneg_left low (by norm_num : 0 ≤ richert)) 1
    have sq := pow_le_pow_left₀ (le_max_left 0 _) (max_le_max le_rfl dcmp) 2
    have quad : 1 + (max 0 (markedExponent t/ordinaryHeight-3))^2/4 ≤
        1 + (max 0 (markedExponent a/ordinaryHeight-3))^2/4 :=
      add_le_add_right (div_le_div_of_nonneg_right sq (by norm_num)) 1
    exact mul_le_mul (mul_le_mul_of_nonneg_left lin (by norm_num)) quad
      (by positivity) (mul_nonneg (by norm_num) (wt a (low.trans (tb.trans hi))))
  rw [ident]
  apply (div_le_div_of_nonneg_right numle tpos.le).trans
  exact div_le_div_of_nonneg_left
    (by unfold numer; exact mul_nonneg (mul_nonneg (by norm_num) (wt a (low.trans (tb.trans hi)))) (by positivity))
    bpos dlow

/-- Summing the same reciprocal-bin estimate over a fixed mark partition
controls the complete prime-weight sensitivity at every height L ≥ 1000. -/
theorem marked_sensitivity {n : ℕ} (theta : DyadicPrimeMass.Theta4)
    (height : 1000 ≤ logReference n) :
    (∑ p ∈ markedPrimes (logReference n), sensitivity (log p/logReference n)/p) ≤ 1.028 := by
  classical
  let L := logReference n
  let P := markedPrimes L
  let F (p : ℕ) := sensitivity (log p/L)/p
  let bands : Finset (Fin 3 × Fin 64) := Finset.univ
  let left (z : Fin 3 × Fin 64) : ℝ := mesh z.1 z.2
  let right (z : Fin 3 × Fin 64) : ℝ := mesh z.1 ((z.2:ℕ)+1)
  let covers (z : Fin 3 × Fin 64) (p : ℕ) : Prop :=
    left z ≤ log p/L ∧ log p/L ≤ right z
  have lp : 0 < L := by linarith only [height]
  have limits (p : ℕ) (hp : p ∈ P) : ordinaryHeight ≤ log p/L ∧ log p/L ≤ lastHeight := by
    obtain ⟨prime,lo,hi⟩ := mem_markedPrimes.mp hp
    have pp : (0:ℝ) < p := by exact_mod_cast prime.pos
    exact ⟨(le_div_iff₀ lp).mpr (by simpa only [log_exp] using log_le_log (exp_pos _) lo),
      (div_le_iff₀ lp).mpr (by simpa only [log_exp] using log_le_log pp hi.le)⟩
  have f0 (p : ℕ) (hp : p ∈ P) : 0 ≤ F p :=
    div_nonneg (sensitivity_nonneg (limits p hp).2) (Nat.cast_nonneg _)
  have majorant : (∑ p ∈ P, F p) ≤ ∑ z ∈ bands, ∑ p ∈ P.filter (covers z), F p := by
    simp only [sum_filter]
    rw [sum_comm]
    apply sum_le_sum
    intro p hp
    obtain ⟨k,i,lo,hi⟩ := cover (limits p hp).1 (limits p hp).2
    have one : (if covers (k,i) p then F p else 0) = F p := ite_eq_left ⟨lo,hi⟩
    calc
      F p = (if covers (k,i) p then F p else 0) := one.symm
      _ ≤ ∑ z ∈ bands, if covers z p then F p else 0 :=
        single_le_sum (f := fun z => if covers z p then F p else 0)
          (fun z _ => by split
                         · exact f0 p hp
                         · exact le_rfl) (mem_univ (k,i))
  refine majorant.trans ?_
  have each (z : Fin 3 × Fin 64) : (∑ p ∈ P.filter (covers z), F p) ≤
      (rationalCharge (mesh z.1 z.2) (mesh z.1 ((z.2:ℕ)+1)):ℝ) := by
    have below : ordinaryHeight ≤ left z := (mesh_bounds _ _ (by omega : (z.2:ℕ) ≤ 64)).1
    have hi : right z ≤ lastHeight := (mesh_bounds _ _ (by omega : (z.2:ℕ)+1 ≤ 64)).2
    have ap : 0 < left z := (by norm_num : 0 < ordinaryHeight).trans_le below
    have order : left z ≤ right z := mesh_mono _ (Nat.le_succ _)
    have e0 : 0 ≤ envelope (left z) (right z) := by
      have w : 0 ≤ 1-richert*left z := by
        have hh := order.trans hi
        norm_num at hh ⊢
        linarith only [hh]
      have d := depth_pos hi
      unfold envelope
      exact div_nonneg (by positivity) (mul_nonneg
        ((by norm_num : (0:ℝ) ≤ maxShift).trans d.le) (sub_nonneg.mpr d.le))
    have hl : 100 ≤ left z*L :=
      (by norm_num : (100:ℝ) ≤ ordinaryHeight*1000).trans
        (mul_le_mul below height (by norm_num) (le_of_lt ap))
    have mass := ExplicitPrimeEstimates.prime_bin theta (P.filter (covers z)) lp ap order hl
      (fun p hp => by
        obtain ⟨mem,lo,hi⟩ := mem_filter.mp hp
        have prime := (mem_markedPrimes.mp mem).1
        have pp : (0:ℝ) < p := by exact_mod_cast prime.pos
        exact ⟨prime, (le_log_iff_exp_le pp).mp ((le_div_iff₀ lp).mp lo),
          (log_le_iff_le_exp pp).mp ((div_le_iff₀ lp).mp hi)⟩)
    have shift : 5/(left z*L)^3 ≤ 5/(left z*1000)^3 := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply inv_anti₀ (pow_pos (mul_pos ap (by norm_num)) _)
      exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left height ap.le) _
    calc
      _ ≤ ∑ p ∈ P.filter (covers z), envelope (left z) (right z)*(p:ℝ)⁻¹ := by
        apply sum_le_sum
        intro p hp
        obtain ⟨_,lo,high⟩ := mem_filter.mp hp
        unfold F
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (cell_envelope lo high hi) (by positivity)
      _ ≤ envelope (left z) (right z) * ((right z-left z)/left z + 5/(left z*1000)^3) := by
        rw [← mul_sum]
        have estimate : (∑ p ∈ P.filter (covers z), (p:ℝ)⁻¹) ≤
            (right z-left z)/left z + 5/(left z*L)^3 := by simpa only [one_div] using mass
        exact mul_le_mul_of_nonneg_left (estimate.trans (add_le_add_right shift _)) e0
      _ = _ := (cast_charge _ _).symm
  have calcSum := sum_le_sum (s := bands) (fun z _ => each z)
  apply calcSum.trans
  have enclosure : ((∑ k : Fin 3, ∑ i : Fin 64, rationalCharge (mesh k i) (mesh k ((i:ℕ)+1)) : ℚ):ℝ) ≤ 1.028 := by
    have bound : ((∑ k : Fin 3, ∑ i : Fin 64, rationalCharge (mesh k i) (mesh k ((i:ℕ)+1)) : ℚ):ℝ)
        ≤ ((1.028:ℚ):ℝ) := Rat.cast_le.mpr rational_budget
    exact bound.trans_eq (by norm_num)
  rw [Rat.cast_sum] at enclosure
  simp_rw [Rat.cast_sum] at enclosure
  simpa [bands, Fintype.sum_prod_type] using enclosure

theorem shifted_main {n : ℕ} (theta : DyadicPrimeMass.Theta4)
    (height : 1000 ≤ logReference n) :
    0.00681 < ScoreSieveShiftedMass.triangularMean (ScoreSieveShiftedMass.shiftWidth (logReference n))
      (ScoreSieveShiftedMass.harmonic n) :=
  ScoreSieveShiftedHarmonic.averaged_harmonic_lower theta height (marked_sensitivity theta height)

#print axioms shifted_main

end
end OppermannP2.ScoreSieveShiftSensitivity
