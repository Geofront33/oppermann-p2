import OppermannP2.Analytic.AdaptivePairAxis
import OppermannP2.Analytic.AdaptiveLaneDensity
import OppermannP2.Analytic.AdaptiveProfileSeeds
import LegendreP2.DyadicSquarefree

/-! Convert moment certificates into actual modulus set densities for the
D9 pair rectangles. -/

namespace OppermannP2.AdaptivePairDensity

open Finset Real LegendreP2
open AdaptiveLaneDensity (bin)
open AdaptiveSupport (Brackets profileWeight)
open AdaptiveProfileSeeds (rate)
open AdaptiveWindow (moduli)
open AdaptiveWords (profileValue)
open HalfTable (quarterPrefix)
open BlockSieve (divisor)

open private AdaptiveSupport.squarefree_divisor from OppermannP2.Analytic.AdaptiveSupport

noncomputable section

theorem box {support : Finset (Finset ℕ)} (positive : ∀ d ∈ moduli support, 0 < d)
    (r : ℕ) : bin support r ⊆ Ico (2^r) (2*2^r) := by
  intro d hd
  obtain ⟨inside, log⟩ := mem_filter.mp hd
  have p := (positive d inside).ne'
  have low := Nat.log2_self_le p
  have high := (Nat.log2_lt p).mp (Nat.lt_succ_self d.log2)
  rw [log] at low high
  exact mem_Ico.mpr ⟨low,by simpa only [pow_succ,Nat.mul_comm 2] using high⟩

theorem squarefree {rows : Bool → ℕ → Finset (Finset ℕ)} {cut j d : ℕ}
    (brackets : Brackets (quarterPrefix cut) rows) (b : Bool)
    (hd : d ∈ moduli (rows b j)) : Squarefree d := by
  obtain ⟨S,hs,rfl⟩ := mem_image.mp hd
  exact AdaptiveSupport.squarefree_divisor
    (fun _ p => (HalfTable.mem_quarterPrefix.mp ((brackets.supported b j S hs).1 p)).1)

theorem dlt {rows : Bool → ℕ → Finset (Finset ℕ)} {cut j d B : ℕ}
    (brackets : Brackets (quarterPrefix cut) rows) (b : Bool) (height : j ≤ 4*B) (big : 2 ≤ B)
    (hd : d ∈ moduli (rows b j)) : d < 2^B := by
  have sq := squarefree brackets b hd
  obtain ⟨S,hs,rfl⟩ := mem_image.mp hd
  have src := brackets.supported b j S hs
  have prime (p : ℕ) (hp : p ∈ S) : p.Prime := (HalfTable.mem_quarterPrefix.mp (src.1 hp)).1
  have ppow (p : ℕ) (hp : p ∈ S) : p^4 ≤ (2:ℕ)^(CompletePrimes.score p) := by
    have h := Nat.lt_size_self (p^4-1)
    have pp : 0 < p^4 := Nat.pow_pos (prime p hp).pos
    unfold CompletePrimes.score
    omega
  have total : (divisor S)^4 ≤ (2:ℕ)^(4*B) := by
    unfold divisor
    rw [← Finset.prod_pow]
    calc
      _ ≤ ∏ p ∈ S, (2:ℕ)^(CompletePrimes.score p) := Finset.prod_le_prod ppow
      _ = (2:ℕ)^(∑ p ∈ S,CompletePrimes.score p) := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (src.2.trans height)
  have leq : divisor S ≤ 2^B := by
    rw [Nat.mul_comm 4 B,pow_mul] at total
    exact (Nat.pow_le_pow_iff_left (by decide : 4≠0)).mp total
  refine lt_of_le_of_ne leq (fun eq => ?_)
  rw [eq,Nat.squarefree_pow_iff (by decide : 2≠1) (by omega : B≠0)] at sq
  omega

theorem deficit {rows : Bool → ℕ → Finset (Finset ℕ)} {cut j B k : ℕ}
    (brackets : Brackets (quarterPrefix cut) rows) (strong b : Bool) (hk : k ≤ B) (level : j ≤ 4*B)
    (w : ℕ) (support : profileWeight (AdaptiveMoments.weight strong)
      (DeficitSupport.slackPrice (rate strong) k) j (rows b j) ≤ profileValue w) :
    ((bin (rows b j) (B-k)).card:ℝ) ≤
      BrunBudget.value (w <<< (AdaptiveMoments.degree strong*k)) * ((2^(B-k):ℕ):ℝ) := by
  let D := bin (rows b j) (B-k)
  have prime (S : Finset ℕ) (hs : S ∈ rows b j) (p : ℕ) (hp : p ∈ S) : p.Prime :=
    (HalfTable.mem_quarterPrefix.mp ((brackets.supported b j S hs).1 hp)).1
  have score (S : Finset ℕ) (hs : S ∈ rows b j) :
      ∑ p ∈ S, CompletePrimes.score p ≤ j := (brackets.supported b j S hs).2
  have sub : D ⊆ (rows b j).image divisor := fun _ h => (mem_filter.mp h).1
  have bounds (d : ℕ) (hd : d ∈ D) : 2^(B-k) ≤ d ∧ d < 2^(B-k+1) := by
    have h := mem_Ico.mp (box (fun _ hm => (AdaptivePairAxis.smooth_moduli brackets b j hm).1) (B-k) hd)
    exact ⟨h.1, by simpa only [pow_succ,Nat.mul_comm 2] using h.2⟩
  have nonnegative : 0 ≤ rate strong := by unfold rate; positivity
  have weight_eq : AdaptiveMoments.weight strong =
      (fun p : ℕ => (p:ℝ)⁻¹*(2:ℝ)^(-rate strong*DeficitSupport.primeDeficit p)) := by
    funext p
    unfold AdaptiveMoments.weight rate
    apply congrArg (fun e : ℝ => (p:ℝ)⁻¹*(2:ℝ)^e)
    ring
  rw [weight_eq] at support
  have h := AdaptiveWords.densityWord_sound hk level (μ := rate strong)
    nonnegative prime score D sub bounds w support
  have exponent : (4:ℝ)*rate strong*(k:ℝ) = ((AdaptiveMoments.degree strong*k:ℕ):ℝ) := by
    unfold rate
    push_cast
    ring
  have product : (2:ℝ)^(4*rate strong*(k:ℝ))*profileValue w =
      profileValue (w <<< (AdaptiveMoments.degree strong*k)) := by
    rw [exponent,rpow_natCast,Nat.shiftLeft_eq]
    unfold profileValue
    push_cast
    ring
  rw [product] at h
  have scaled := (div_le_iff₀ (by positivity : (0:ℝ) < (2:ℝ)^(B-k:ℕ))).mp h
  simpa only [D,profileValue,BrunBudget.value,BrunBudget.unit,Nat.cast_pow,Nat.cast_ofNat] using scaled

end

end OppermannP2.AdaptivePairDensity
