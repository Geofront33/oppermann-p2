module

public import LegendreP2.TwoCutNumeric
public import LegendreP2.SimdVerifiedBank

@[expose] public section

namespace LegendreP2.BuchstabTwoCut
open FiniteSieve Finset
set_option maxRecDepth 10000

private theorem up_mul (a b : ℕ) (pos : 0<b) : a ≤ Elementary.up a b*b := by
  rw [Nat.mul_comm]
  exact (ceilDiv_le_iff_le_mul pos).mp (le_refl (a ⌈/⌉ b))

private theorem one_prime (A p : ℕ) (hp : 0<p) :
    Elementary.up A p ≤ 1+A*Elementary.up (2^70) p/2^70 := by
  have bound : Elementary.up A p≤1+A/p := by
    unfold Elementary.up
    rw [Nat.add_comm 1]
    exact (Nat.div_le_div_right (by omega : A+p-1≤A+p)).trans_eq (Nat.add_div_right A hp)
  apply bound.trans (Nat.add_le_add_left _ 1)
  apply (Nat.le_div_iff_mul_le (by decide : 0<(2:ℕ)^70)).mpr
  apply Nat.le_of_mul_le_mul_right (c:=p) _ hp
  calc
    A/p*2^70*p = (A/p*p)*2^70 := by ring
    _ ≤ A*2^70 := Nat.mul_le_mul_right _ (Nat.div_mul_le_self A p)
    _ ≤ A*(Elementary.up (2^70) p*p) := Nat.mul_le_mul_left A (up_mul _ _ hp)
    _ = _ := by ring

private theorem add_fee (F : ℕ→ℕ) (k e : ℕ) (bs : List ReciprocalBin) :
    1+F k*e/2^70+smallFee F bs ≤ smallFee F (addReciprocal k e bs) := by
  cases bs with
  | nil => simp [addReciprocal,smallFee]
  | cons b bs =>
    by_cases same : b.score=k
    · have sd : F k*e/2^70+F k*b.mass/2^70 ≤ F k*(b.mass+e)/2^70 := by
        apply (Nat.le_div_iff_mul_le (by decide : 0<(2:ℕ)^70)).mpr
        rw [Nat.add_mul,mul_add]
        have x := Nat.div_mul_le_self (F k*e) (2^70)
        have y := Nat.div_mul_le_self (F k*b.mass) (2^70)
        exact (Nat.add_le_add x y).trans_eq (Nat.add_comm ..)
      simp only [addReciprocal,same,if_true,smallFee,List.map_cons,List.sum_cons]
      omega
    · simp [addReciprocal,same,smallFee,Nat.add_assoc]

private theorem aggregate (F : ℕ→ℕ) (z : ℕ) (scored : List (ℕ×ℕ)) :
    (scored.map (fun pk => if z≤pk.1 then Elementary.up (F pk.2) pk.1 else 0)).sum ≤
      smallFee F (reciprocalBins (2^70) z scored) := by
  induction scored with
  | nil => simp [reciprocalBins,smallFee]
  | cons v xs ih =>
    obtain ⟨p,k⟩ := v
    simp only [List.map_cons,List.sum_cons,reciprocalBins]
    by_cases included : z≤p
    · by_cases hp : 0<p
      · rw [if_pos included,if_pos ⟨included,hp⟩]
        exact (Nat.add_le_add (one_prime _ _ hp) ih).trans (add_fee ..)
      · have eq : p=0 := by omega
        subst p; simpa [included,Elementary.up] using ih
    · simpa [included] using ih

/-- Real reciprocal fees for the complete set of small marked primes. Each
prime gets one unit rounding allowance, and the exact 70-bit bin totals
are independently certified against all bits of the prime bitmap. -/
theorem smallFee_actual (F : ℕ→ℕ) (k : ℕ) :
    (∑ p∈smallSet (2^k),(F (smallScore p):ℝ)/p) ≤ (smallFee F (SimdReciprocal.bins k):ℝ) := by
  let ps := CompletePrimes.primeList CompletePrimes.limit
  have nd : ps.Nodup := (CompletePrimes.primeList_sorted _).imp (fun h => ne_of_lt h)
  have primeSet : ps.toFinset = Nat.primesBelow (2^22) := by
    ext p
    simpa only [ps,CompletePrimes.limit,List.mem_toFinset,Nat.mem_primesBelow] using (CompletePrimes.primeList_spec le_rfl p)
  have count : (∑ p∈smallSet (2^k), Elementary.up (F (smallScore p)) p) =
      ((scoreList ps).map (fun pk => if 2^k≤pk.1 then Elementary.up (F pk.2) pk.1 else 0)).sum := by
    unfold smallSet
    rw [←primeSet,Finset.sum_filter,List.sum_toFinset _ nd]
    simp [scoreList,List.map_map,Function.comp_def]
  have assembled := aggregate F (2^k) (scoreList ps)
  rw [SimdReciprocal.bins_eq SimdReciprocal.allBins_checked,←count] at assembled
  apply le_trans _ (by exact_mod_cast assembled :
      ((∑ p∈smallSet (2^k),Elementary.up (F (smallScore p)) p):ℝ) ≤ (smallFee F (SimdReciprocal.bins k):ℝ))
  push_cast
  apply sum_le_sum
  intro p hp
  have pr := (Nat.mem_primesBelow.mp (mem_filter.mp hp).1).2
  apply (div_le_iff₀ (Nat.cast_pos.mpr pr.pos : 0<(p:ℝ))).mpr
  exact_mod_cast up_mul (F (smallScore p)) p pr.pos

end LegendreP2.BuchstabTwoCut
