module

public import LegendreP2.RosserShortAxis
public import LegendreP2.DyadicAxisDensity

@[expose] public section

namespace LegendreP2.Rosser
open Finset Real DyadicAxisDensity
noncomputable section

/-- The density multiplier of a short dyadic axis, applied directly to
the monomials of the actual upper Rosser polynomial. A prescribed divisor
is removed before the height and smoothness tests. -/
theorem upper_axis_bound (theta : DyadicPrimeMass.Theta4) {ss : List SieveStep}
    (sorted : ss.Pairwise (fun a b => b.score≤a.score)) (distinct : (ss.map SieveStep.prime).Nodup)
    (primes : ∀v∈ss,v.prime.Prime) {z : ℝ} (hz : 0≤z)
    (below : ∀v∈ss,(v.prime:ℝ)≤z)
    (score : ∀v∈ss,(v.prime:ℝ)≤(2:ℝ)^((v.score:ℝ)/4))
    {j s r : ℕ} (hs : 0<s) (col : Fin 7)
    (smooth : min z ((2:ℝ)^((j:ℝ)/12))≤((2:ℝ)^r)^((exponent col:ℝ)/300))
    (D : Finset ℕ) (c : ℕ→ℝ) (unit : ∀d∈D,|c d|≤1)
    (support : ∀d∈D,∃ xs∈monomials ss true j,xs.prod=d)
    (divides : ∀d∈D,s∣d) (region : ∀d∈D,2^r≤d/s ∧ d/s<2*2^r) :
    ∑ d∈D,c d^2≤axisPPM r col/1000000*(2:ℝ)^r := by
  have source (d : ℕ) (hd : d∈D) :
      Squarefree d ∧ ∀p∈d.primeFactors, (p:ℝ)≤min z ((2:ℝ)^((j:ℝ)/12)) := by
    obtain ⟨xs,h,rfl⟩ := support d hd
    exact upper_modulus sorted distinct primes below score h
  apply divided_square_sum theta hs col (le_min hz (by positivity)) smooth D c unit divides region
  · exact fun d hd => (source d hd).1
  · intro d hd p hp
    have dvd : d/s∣d := ⟨s,(Nat.div_mul_cancel (divides d hd)).symm⟩
    exact (source d hd).2 _ (Nat.primeFactors_mono dvd (source d hd).1.ne_zero hp)

end
end LegendreP2.Rosser
