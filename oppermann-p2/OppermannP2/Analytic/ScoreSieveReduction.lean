import OppermannP2.Analytic.ScoreSievePhysical
import OppermannP2.Analytic.ScoreSieveCount

/-! The spatial input to the high score-sieve proof is one discrepancy
bound for the actual signed, odd, triangulated sieve. -/

namespace OppermannP2.ScoreSieveReduction

open Real Finset LegendreP2 TentTailCount ScoreSievePhysical
open ScoreSieveAverage ScoreSieveFirstLayer
open scoped Classical
open private average_abs_le from OppermannP2.Analytic.ScoreSieveTransport
open private half_endpoints from OppermannP2.Analytic.TailModel

noncomputable section

def SpatialBoundWith (envelope : ℝ → ℝ) (n A B : ℕ) : Prop :=
  ∀ terminal : ℕ → ℤ,
    (∀ p ∈ primesBelow (cutoff n), ∃ w > 0, (terminal p,w) ∈ EulerScoreLaw.law p) →
    |signedRemainder n A B terminal| ≤
      ((halfRadius (B-A):ℝ)*Volume.sieveVolume (cutoff n)) *
        envelope (logReference n)

abbrev SpatialBound := SpatialBoundWith ScoreSieveSpatialBudget.envelope
abbrev TaperedSpatialBound := SpatialBoundWith ScoreSieveSpatialBudget.taperedEnvelope

theorem mass_of_spatial {n A B : ℕ} (theta : DyadicPrimeMass.Theta4)
    (height : 1430 ≤ logReference n) {envelope : ℝ → ℝ}
    (spatial : SpatialBoundWith envelope n A B) :
    (0.0087 - envelope (logReference n)) *
      ((halfRadius (B-A):ℝ)*Volume.sieveVolume (cutoff n)) ≤ signedMass n A B := by
  let z := cutoff n
  let L := logReference n
  let ps := primesBelow z
  let P := markedPrimes L
  let rV : ℝ := (halfRadius (B-A):ℝ)*Volume.sieveVolume z
  have lp : 0 < L := by linarith only [height]
  have hz : 3 ≤ z := (by norm_num at height ⊢; linarith only [height] :
    (3:ℝ) ≤ (31/250:ℝ)*L+1).trans (add_one_le_exp _)
  have primes := primesBelow_spec z
  have nonneg (p : ℕ) (hp : p ∈ ps) (entry : ℤ × ℝ) (mem : entry ∈ EulerScoreLaw.law p) :
      0 ≤ entry.2 :=
    EulerScoreLaw.law_nonneg (by have := ((primes.complete p).mp hp).2.1; omega) mem
  have avgCombined : average EulerScoreLaw.law ps (combined n A B) ≤ signedMass n A B := by
    rw [← average_const primes.normalized (signedMass n A B)]
    exact average_mono primes.nodup nonneg (fun c _ => combined_le lp hz c)
  have avgRemainder := (abs_le.mp (average_abs_le primes.normalized primes.nodup nonneg spatial)).1
  have main := ScoreSieveMain.normalized_main theta height P fun p hp => by
    obtain ⟨prime,lo,hi⟩ := mem_markedPrimes.mp hp
    exact ⟨prime,lo,hi.le⟩
  have mainWeighted := mul_le_mul_of_nonneg_left main.le (show 0 ≤ rV by
    exact mul_nonneg (Nat.cast_nonneg _) (Volume.sieveVolume_pos _).le)
  have eq := combined_average (n:=n) (A:=A) (B:=B) hz
  change average EulerScoreLaw.law ps (combined n A B) =
    rV * ScoreSieveMain.normalizedMain n P + average EulerScoreLaw.law ps (signedRemainder n A B) at eq
  rw [eq] at avgCombined
  change -(rV*envelope L) ≤
    average EulerScoreLaw.law ps (signedRemainder n A B) at avgRemainder
  change (0.0087-envelope L)*rV ≤ _
  linarith only [mainWeighted, avgRemainder, avgCombined]

theorem count_at {n A B : ℕ} (hn : 2 ≤ n) (ha : n^2 ≤ A) (hab : A < B) (hb : B ≤ n^2+2*n)
    (theta : DyadicPrimeMass.Theta4) (height : 2093 * log 2 ≤ logReference n)
    (length : 0.99 * sqrt (reference n) ≤ ((B-A:ℕ):ℝ)) (spatial : SpatialBound n A B) :
    ((B-A:ℕ):ℝ) / (450 * logReference n) < (((Ioo A B).filter IsP2).card:ℝ) :=
  ScoreSieveCount.count_at hn ha hab hb theta height length
    (mass_of_spatial theta (by linarith only [height,log_two_gt_d9]) spatial)

theorem count_tapered_at {n A B : ℕ} (hn : 2 ≤ n) (ha : n^2 ≤ A) (hab : A < B) (hb : B ≤ n^2+2*n)
    (theta : DyadicPrimeMass.Theta4) (height : 2064 * log 2 ≤ logReference n)
    (length : 0.99 * sqrt (reference n) ≤ ((B-A:ℕ):ℝ)) (spatial : TaperedSpatialBound n A B) :
    ((B-A:ℕ):ℝ) / (5000 * logReference n) < (((Ioo A B).filter IsP2).card:ℝ) :=
  ScoreSieveCount.count_tapered_at hn ha hab hb theta height length
    (mass_of_spatial theta (by linarith only [height,log_two_gt_d9]) spatial)

private theorem holdsAt_of_counts {n height : ℕ} {divisor : ℝ}
    (minHeight : 16 ≤ height) (lo : Nat.sqrt (2^height) ≤ n) (divisorNN : 0 ≤ divisor)
    (count : ∀ (side : Bool), let (A,B) := TailModel.ends n side
      n^2 ≤ A → A < B → B ≤ n^2+2*n → 199 ≤ n →
      (height:ℝ) * log 2 ≤ logReference n →
      0.99 * sqrt (reference n) ≤ ((B-A:ℕ):ℝ) →
      ((B-A:ℕ):ℝ) / (divisor * logReference n) < (((Ioo A B).filter IsP2).card:ℝ)) :
    HoldsAt n := by
  have square : (n+1)^2=n^2+2*n+1 := by ring
  have binary : 2^height ≤ n^2+2*n := by
    have past := (Nat.lt_succ_sqrt' (2^height)).trans_le
      (Nat.pow_le_pow_left (Nat.succ_le_succ lo) 2)
    rw [Nat.succ_eq_add_one,square] at past
    exact Nat.lt_succ_iff.mp past
  have small : (2:ℕ)^16 ≤ n^2+2*n :=
    (Nat.pow_le_pow_right (by decide) minHeight).trans binary
  have hn : 199 ≤ n := by
    by_contra! h
    have h' : n ≤ 198 := by omega
    have upper := add_le_add (Nat.pow_le_pow_left h' 2) (Nat.mul_le_mul_left 2 h')
    exact (by decide : ¬ (2:ℕ)^16 ≤ 198^2+2*198) (small.trans upper)
  have realBinary : (2:ℝ)^height ≤ reference n := by exact_mod_cast binary
  have hlog := log_le_log (by positivity) realBinary
  rw [log_pow] at hlog
  have heightPos : (0:ℝ) < height := by exact_mod_cast (by omega : 0 < height)
  have lp : 0 < logReference n :=
    (mul_pos heightPos (by linarith only [log_two_gt_d9])).trans_le hlog
  have root : sqrt (reference n) ≤ (n:ℝ)+1 := by
    apply (sqrt_le_iff).mpr
    refine ⟨by positivity, ?_⟩
    have bound : n^2+2*n ≤ (n+1)^2 := by omega
    exact_mod_cast bound
  have witness (side : Bool) :
      ∃ m, (TailModel.ends n side).1 < m ∧ m < (TailModel.ends n side).2 ∧ IsP2 m := by
    obtain ⟨ha, hab, hb, hwidth⟩ := half_endpoints hn side
    change (TailModel.ends n side).2 < (n+1)^2 at hb
    have hr : (TailModel.ends n side).2 ≤ n^2+2*n := by rw [square] at hb; omega
    change n-1 ≤ (TailModel.ends n side).2 - (TailModel.ends n side).1 at hwidth
    have windowCast : ((n-1:ℕ):ℝ) ≤
        (((TailModel.ends n side).2 - (TailModel.ends n side).1:ℕ):ℝ) := by exact_mod_cast hwidth
    rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one] at windowCast
    have nLarge : (199:ℝ) ≤ n := by exact_mod_cast hn
    have length := (mul_le_mul_of_nonneg_left root (by norm_num : (0:ℝ) ≤ 0.99)).trans
      (by linarith only [windowCast,nLarge] : 0.99*((n:ℝ)+1) ≤
        (((TailModel.ends n side).2 - (TailModel.ends n side).1:ℕ):ℝ))
    have positiveCount := count side ha hab hr hn hlog length
    have card := (div_nonneg (Nat.cast_nonneg _) (mul_nonneg divisorNN lp.le)).trans_lt positiveCount
    obtain ⟨m, hm⟩ := card_pos.mp (Nat.cast_pos.mp card)
    obtain ⟨inside,good⟩ := mem_filter.mp hm
    exact ⟨m,(mem_Ioo.mp inside).1,(mem_Ioo.mp inside).2,good⟩
  obtain ⟨m,lo₁,hi₁,good₁⟩ := witness false
  obtain ⟨k,lo₂,hi₂,good₂⟩ := witness true
  simp only [TailModel.ends,Bool.false_eq_true,ite_false,ite_true] at lo₁ hi₁ lo₂ hi₂
  exact ⟨⟨m,lo₁,by omega,good₁⟩,⟨k,lo₂,by omega,good₂⟩⟩

theorem holdsAt_of_spatial {n : ℕ} (theta : DyadicPrimeMass.Theta4)
    (lo : Nat.sqrt (2^2093) ≤ n)
    (spatial : ∀ side : Bool, SpatialBound n (TailModel.ends n side).1 (TailModel.ends n side).2) :
    HoldsAt n := by
  apply holdsAt_of_counts (by decide : 16 ≤ 2093) lo (by norm_num : (0:ℝ) ≤ 450)
  intro side ha hab hb hn height length
  exact count_at (by omega : 2 ≤ n) ha hab hb theta height length (spatial side)

theorem holdsAt_of_tapered_spatial {n : ℕ} (theta : DyadicPrimeMass.Theta4)
    (lo : Nat.sqrt (2^2064) ≤ n)
    (spatial : ∀ side : Bool, TaperedSpatialBound n (TailModel.ends n side).1 (TailModel.ends n side).2) :
    HoldsAt n := by
  apply holdsAt_of_counts (by decide : 16 ≤ 2064) lo (by norm_num : (0:ℝ) ≤ 5000)
  intro side ha hab hb hn height length
  exact count_tapered_at (by omega : 2 ≤ n) ha hab hb theta height length (spatial side)

#print axioms mass_of_spatial
#print axioms holdsAt_of_spatial
#print axioms holdsAt_of_tapered_spatial

end
end OppermannP2.ScoreSieveReduction
