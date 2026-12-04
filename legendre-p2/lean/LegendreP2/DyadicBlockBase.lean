module

public import LegendreP2.DyadicBlockFirstA
public import LegendreP2.DyadicBlockFirstB
public import LegendreP2.DyadicBlockFirstC
public import LegendreP2.DyadicBlockFirstD

@[expose] public section

namespace LegendreP2.DyadicBlockMachine
open BlockSieve DoubleMark Finset
open FiniteSieve.SimdWords (digit)
set_option exponentiation.threshold 1000000
set_option maxRecDepth 30000

theorem first_dimensions {n : ℕ} (hn : 0<n) (lo : 2096≤score (n^2+2*n))
    (hi : score (n^2+2*n)<2097) : 2^262≤n ∧ n^2+2*n≤2^525 := by
  let X := n^2+2*n
  have pos : 0<(X:ℝ) := by dsimp [X]; positivity
  change 2096≤4*Real.logb 2 (X:ℝ) at lo
  change 4*Real.logb 2 (X:ℝ)<2097 at hi
  have l : (524:ℝ)≤Real.logb 2 (X:ℝ) := by linarith only [lo]
  have u : Real.logb 2 (X:ℝ)≤525 := by linarith only [hi]
  have hp : (2:ℝ)^(524:ℕ)≤(X:ℝ) := by
    rw [←Real.rpow_natCast]
    exact (Real.le_logb_iff_rpow_le (by norm_num) pos).mp l
  have hq : (X:ℝ)≤(2:ℝ)^(525:ℕ) := by
    rw [←Real.rpow_natCast]
    exact (Real.logb_le_iff_le_rpow (by norm_num) pos).mp u
  exact ⟨length_lower (show 2^(2*262)≤X by exact_mod_cast hp),by exact_mod_cast hq⟩

/-- End state after all 198 prime blocks used by the first second-volume row. -/
theorem first_state {C : ℝ} (dusart : Cutpoints.Dusart56 C) {n : ℕ} (hn : 0<n)
    (lo : 2096≤score (n^2+2*n)) (hi : score (n^2+2*n)<2097) :
    TrueWord n (prefixPrimes 212) 1061 FirstD.output := by
  obtain ⟨len,H⟩:=first_dimensions hn lo hi
  have zero := seedWord_true len FirstA.seed_eq
  have a := iterate_true (h:=524) dusart hn H zero FirstA.transition
  rw [show FirstA.output=FirstB.input by rfl] at a
  have b := iterate_true (h:=524) (lo:=30) (steps:=58) dusart hn H a FirstB.transition
  rw [show FirstB.output=FirstC.input by rfl] at b
  have c := iterate_true (h:=524) (lo:=88) (steps:=64) dusart hn H b FirstC.transition
  rw [show FirstC.output=FirstD.input by rfl] at c
  exact iterate_true (h:=524) (lo:=152) (steps:=60) dusart hn H c FirstD.transition

noncomputable def firstBaseNum : ℕ := S-digit (lane FirstD.output false) 0

theorem first_base_numeric : firstBaseNum=8779074324649 := by decide +kernel

theorem base_of_word {n K B v : ℕ} {w : Pair} (positive : 0<n) (live : 0<K)
    (realState : TrueWord n (prefixPrimes v) K w) (price : B+digit (lane w false) 0≤S) :
    (B:ℝ)*((n:ℝ)*V (prefixPrimes v)) ≤ (Dyadic.Q:ℝ)*raw n 1 (prefixPrimes v) := by
  have cap : (B:ℝ)+(digit (lane w false) 0:ℝ)≤S := by exact_mod_cast price
  have S0 : 0<(S:ℝ) := by norm_num [S]
  have np : 0<(n:ℝ) := Nat.cast_pos.mpr positive
  have vp := V_pos (B:=prefixPrimes v) (fun p hp=>(mem_prefix.mp hp).1)
  have h := (realState 1 0 (by decide) (by norm_num [Scored]) live).1
  have l : (B:ℝ)/S≤T n 1 (prefixPrimes v)/V (prefixPrimes v) := by
    have c := (div_le_one S0).mpr cap
    rw [add_div] at c
    linarith only [c,h]
  have p := (le_div_iff₀ vp).mp l
  simp only [T,Nat.cast_one] at p
  change (B:ℝ)*((n:ℝ)*V (prefixPrimes v))≤(S:ℝ)*raw n 1 (prefixPrimes v)
  field_simp [S0.ne',np.ne'] at p
  linarith only [p]

/-- The first numerical base lower bound is a theorem about every square
in the row, with the common normalization n times its actual sieve density. -/
theorem first_base {C : ℝ} (dusart : Cutpoints.Dusart56 C) {n : ℕ} (hn : 0<n)
    (lo : 2096≤score (n^2+2*n)) (hi : score (n^2+2*n)<2097) :
    (firstBaseNum:ℝ)*((n:ℝ)*V (DyadicMass.primesBelow (Dyadic.cutoff 2096))) ≤
      (Dyadic.Q:ℝ)*∑ m∈Dyadic.survivors n 2096,WindowMass.weight n m := by
  rw [DyadicMass.actual_base]
  rw [Dyadic.cutoff,show Dyadic.Z 2096=212 by decide +kernel,←cutoff_prefix 212]
  apply base_of_word hn (by decide) (first_state dusart hn lo hi)
  decide +kernel

end LegendreP2.DyadicBlockMachine
