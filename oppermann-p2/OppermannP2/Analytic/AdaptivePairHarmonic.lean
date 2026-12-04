import OppermannP2.D9Ledger
import OppermannP2.Analytic.AdaptivePairWord

/-! Reciprocal mass and score bounds on the clipped D9 pair boxes. -/

namespace OppermannP2.AdaptivePairHarmonic

open Finset LegendreP2
open DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open HalfTable (scale halfTableVolume)
open private mass_lower relVolume volume_nonneg' from OppermannP2.FineD9Pairs
open private sum_over_quarters from OppermannP2.FineD9
open private orderedPairs_injective from OppermannP2.Analytic.AdaptiveWindow
open private block_log from OppermannP2.D9PairBoxes
open private pairBitCap boundary_le_pair_cap from OppermannP2.D9Ledger

set_option maxRecDepth 4096

abbrev lower (p : ℕ) : ℕ := max 190 (4*p)
abbrev cut (p : ℕ) : ℕ := 4*(p+1)
abbrev gap (p q : ℕ) : ℕ := 1002-cut p-cut q

noncomputable def box (p q : ℕ) : Finset (ℕ×ℕ) :=
  FinePrimeMass.block (4*lower p) (4*cut p) ×ˢ FinePrimeMass.block (16*q) (4*cut q)

def mass (lo hi : ℕ) : ℕ :=
  ∑ i ∈ Ico lo hi, FineD9.quarterMassLowerWord i

def word (p q : ℕ) : ℕ :=
  mass (lower p) (cut p) * mass (4*q) (cut q) * 190 * 27^4 /
    (scale * cut p * (27^4+11))

theorem ordered {p q : ℕ} (hp : 47 ≤ p) (pq : p < q) :
    ∀ r ∈ box p q, r.1.Prime ∧ r.2.Prime ∧ r.1 < r.2 := by
  intro r hr
  obtain ⟨l,u⟩ := mem_product.mp hr
  have left := (FinePrimeMass.mem_block (by unfold lower; omega : 16 < 4*lower p)
    (by unfold lower cut; omega : 4*lower p ≤ 4*cut p)).mp l
  have right := (FinePrimeMass.mem_block (by omega : 16 < 16*q)
    (by unfold cut; omega : 16*q ≤ 4*cut q)).mp u
  refine ⟨left.1, right.1, ?_⟩
  have across := FineD9.boundary_mono (show 4*cut p ≤ 16*q by unfold cut; omega)
  exact_mod_cast left.2.2.trans_le (across.trans right.2.1)

theorem before_cut {p q : ℕ} (hp : 47 ≤ p) :
    ∀ r ∈ box p q, (r.1:ℝ) < DyadicPrimeMass.boundary (cut p) := by
  intro r hr
  rw [← FineD9.boundary_quarter]
  exact ((FinePrimeMass.mem_block (by unfold lower; omega : 16 < 4*lower p)
    (by unfold lower cut; omega : 4*lower p ≤ 4*cut p)).mp (mem_product.mp hr).1).2.2

theorem gap_le {p q : ℕ} (hp : 47 ≤ p) (pq : p < q) (sum : cut p+cut q ≤ 1002) :
    ∀ r ∈ box p q, (gap p q:ℝ) ≤ max 0
      (1957-955-(SievePointwise.score r.1+SievePointwise.score r.2)) := by
  intro r hr
  obtain ⟨l,u⟩ := mem_product.mp hr
  have left := FineD9.block_score (by unfold lower; omega : 16 < 4*lower p)
    (by unfold lower cut; omega : 4*lower p ≤ 4*cut p) l
  have right := FineD9.block_score (by omega : 16 < 16*q)
    (by unfold cut; omega : 16*q ≤ 4*cut q) u
  have exactGap : gap p q + cut p + cut q = 1002 := by unfold gap; omega
  have realGap : (gap p q:ℝ) + cut p + cut q = 1002 := by exact_mod_cast exactGap
  unfold cut at left right realGap
  push_cast at left right realGap
  exact le_max_of_le_right (by linarith)

private theorem mass_sound (theta : Theta4) {lo hi : ℕ} (large : 190 ≤ lo) (order : lo ≤ hi) :
    (mass lo hi:ℝ)/scale ≤ ∑ r ∈ FinePrimeMass.block (4*lo) (4*hi), (r:ℝ)⁻¹ := by
  rw [sum_over_quarters _ _ order, mass, Nat.cast_sum, sum_div]
  apply sum_le_sum
  intro k hk
  have largeK := large.trans (mem_Ico.mp hk).1
  have env := mass_lower theta (d := 4) (a := 4*k) (by decide) (by decide) (by omega)
  have eq : FineD9.rangeMassLowerWord 4 (4*k) = FineD9.quarterMassLowerWord k := by
    unfold FineD9.rangeMassLowerWord FineD9.quarterMassLowerWord
    rw [show 4*k+4 = 4*(k+1) by omega, FinePrimeMass.massLower_quarter _ (by omega)]
  rwa [eq, show 4*k+4 = 4*(k+1) by omega] at env

private theorem reciprocal_product (theta : Theta4) {p q : ℕ} (hp : 47 ≤ p) (pq : p < q) :
    ((mass (lower p) (cut p):ℝ)/scale) * ((mass (4*q) (cut q):ℝ)/scale) ≤
      ∑ d ∈ (box p q).image (fun r => (r.1*r.2:ℕ)), (d:ℝ)⁻¹ := by
  classical
  rw [sum_image (orderedPairs_injective (ordered hp pq))]
  have flip (x : ℕ×ℕ) : (((x.1*x.2:ℕ):ℝ))⁻¹ = (x.1:ℝ)⁻¹*(x.2:ℝ)⁻¹ := by
    rw [Nat.cast_mul, mul_inv_rev, mul_comm]
  simp_rw [flip]
  change _ ≤ ∑ r ∈ FinePrimeMass.block (4*lower p) (4*cut p) ×ˢ
    FinePrimeMass.block (16*q) (4*cut q), ((r.1:ℝ)⁻¹ * (r.2:ℝ)⁻¹)
  rw [sum_product]
  simp_rw [← mul_sum, ← sum_mul]
  exact mul_le_mul
    (mass_sound theta (by unfold lower; omega : 190 ≤ lower p) (by unfold lower cut; omega : lower p ≤ cut p))
    (by simpa only [show 4*(4*q) = 16*q by ring] using
      mass_sound theta (by omega : 190 ≤ 4*q) (by unfold cut; omega : 4*q ≤ cut q))
    (by positivity) (sum_nonneg fun _ _ => by positivity)

private theorem floor_word {p q : ℕ} :
    AdaptiveWords.profileValue (word p q) ≤
      ((mass (lower p) (cut p):ℝ)/scale) * ((mass (4*q) (cut q):ℝ)/scale) *
      ((190:ℝ)/cut p * (27^4/(27^4+11))) := by
  let d : ℕ := scale * cut p * (27^4+11)
  let k : ℕ := mass (lower p) (cut p) * mass (4*q) (cut q) * 190 * 27^4
  have pos : 0 < (d:ℝ) := by dsimp [d, scale]; positivity
  have scalePos : 0 < (scale:ℝ) := by norm_num [scale]
  have cutPos : 0 < (cut p:ℝ) := by positivity
  have f : (word p q:ℝ) ≤ (k:ℝ)/d := (le_div_iff₀ pos).mpr (by
    exact_mod_cast (show word p q*d ≤ k from Nat.div_mul_le_self k d))
  have value : AdaptiveWords.profileValue (word p q) = (word p q:ℝ)/scale := by
    norm_num [AdaptiveWords.profileValue, scale]
  rw [value]
  refine (div_le_div_of_nonneg_right f scalePos.le).trans_eq ?_
  dsimp only [k,d]
  push_cast
  field_simp
  ring

/-- The archive's first rounding is a lower bound on the sieve's reciprocal main term. -/
theorem word_sound (theta : Theta4) (root : ThetaRoot) {n p q : ℕ}
    (hp : 47 ≤ p) (pq : p < q) :
    AdaptiveWords.profileValue (word p q) * halfTableVolume n 190 ≤
      (halfRadius n:ℝ) *
        (∑ d ∈ (box p q).image (fun r => (r.1*r.2:ℕ)), (d:ℝ)⁻¹) *
        BlockSieve.V (HalfTable.quarterPrefix (cut p)) := by
  let m : ℝ := ((mass (lower p) (cut p):ℝ)/scale) * ((mass (4*q) (cut q):ℝ)/scale)
  let r : ℝ := (190:ℝ)/cut p * (27^4/(27^4+11))
  let h : ℝ := ∑ d ∈ (box p q).image (fun x => (x.1*x.2:ℕ)), (d:ℝ)⁻¹
  calc
    _ ≤ (m*r)*halfTableVolume n 190 :=
      mul_le_mul_of_nonneg_right floor_word (volume_nonneg' n 190)
    _ = m*(r*halfTableVolume n 190) := mul_assoc ..
    _ ≤ m*halfTableVolume n (cut p) := mul_le_mul_of_nonneg_left
      (relVolume theta root (n := n) (z := 190) (v := cut p) (by decide) (by unfold cut; omega)) (by dsimp [m]; positivity)
    _ ≤ h*halfTableVolume n (cut p) := mul_le_mul_of_nonneg_right
      (reciprocal_product theta hp pq) (volume_nonneg' _ _)
    _ = _ := by unfold halfTableVolume; ring

private theorem ledger_mem {r : ℕ×ℕ} {z J Y : ℕ}
    (p : r.1.Prime) (q : r.2.Prime) (lt : r.1 < r.2)
    (pCap : r.1 < (2:ℕ)^pairBitCap J Y) (qCap : r.2 < (2:ℕ)^pairBitCap J Y)
    (lo : DyadicPrimeMass.boundary z ≤ (r.1:ℝ)) : r ∈ FineD9.ledgerPairs z J Y := by
  classical
  unfold FineD9.ledgerPairs
  exact mem_filter.mpr ⟨mem_product.mpr
    ⟨Nat.mem_primesBelow.mpr ⟨pCap,p⟩, Nat.mem_primesBelow.mpr ⟨qCap,q⟩⟩, lt, lo⟩

set_option maxRecDepth 16000 in
/-- Clipped boxes only contribute to their own bit in the common D9 ledger. -/
theorem subset_ledger_of_fit {p q z J Y : ℕ} (hp : 47 ≤ p) (pq : p < q)
    (start : z ≤ lower p) (live : cut q ≤ J-Y) :
    box p q ⊆ (FineD9.ledgerPairs z J Y).filter
      (fun r => FineD9.primePairBit r = (p,q)) := by
  intro r hr
  change r ∈ FinePrimeMass.block (4*lower p) (4*cut p) ×ˢ
    FinePrimeMass.block (16*q) (4*cut q) at hr
  have l := (mem_product.mp hr).1
  have u := (mem_product.mp hr).2
  have llo : 16 < 4*lower p := by unfold lower; omega
  have lhi : 4*lower p ≤ 4*cut p := by unfold lower cut; omega
  have ulo : 16 < 16*q := by omega
  have uhi : 16*q ≤ 4*cut q := by unfold cut; omega
  have lmem := (FinePrimeMass.mem_block llo lhi).mp l
  have umem := (FinePrimeMass.mem_block ulo uhi).mp u
  have pp : 4*lower p / 16 = p := by unfold lower; omega
  have qq : 16*q / 16 = q := by omega
  have plog := block_log llo lhi (by rw [pp]; unfold cut; omega) l
  have qlog := block_log ulo uhi (by rw [qq]; unfold cut; omega) u
  have cm : cut p ≤ cut q := by unfold cut; omega
  have pCap : r.1 < (2:ℕ)^pairBitCap J Y := by
    exact_mod_cast lmem.2.2.trans_le
      (boundary_le_pair_cap (J := J) (Y := Y) (Nat.mul_le_mul_left 4 (cm.trans live)))
  have qCap : r.2 < (2:ℕ)^pairBitCap J Y := by
    exact_mod_cast umem.2.2.trans_le
      (boundary_le_pair_cap (J := J) (Y := Y) (Nat.mul_le_mul_left 4 live))
  have zlo : DyadicPrimeMass.boundary z ≤ (r.1:ℝ) := by
    rw [← FineD9.boundary_quarter]
    exact (FineD9.boundary_mono (Nat.mul_le_mul_left 4 start)).trans lmem.2.1
  have hlt : r.1 < r.2 := (ordered hp pq r hr).2.2
  have inside : r ∈ FineD9.ledgerPairs z J Y :=
    ledger_mem (r := r) (z := z) (J := J) (Y := Y) lmem.1 umem.1 hlt pCap qCap zlo
  exact mem_filter.mpr ⟨inside, Prod.ext (plog.trans pp) (qlog.trans qq)⟩

theorem subset_ledger {p q : ℕ} (hp : 47 ≤ p) (pq : p < q) (qmax : q ≤ 112) :
    box p q ⊆ (FineD9.ledgerPairs 190 1957 955).filter
      (fun r => FineD9.primePairBit r = (p,q)) :=
  subset_ledger_of_fit (z := 190) (J := 1957) (Y := 955) hp pq (le_max_left _ _)
    (by unfold cut; omega)

end OppermannP2.AdaptivePairHarmonic
