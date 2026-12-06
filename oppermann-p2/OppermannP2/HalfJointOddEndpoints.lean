import OppermannP2.HalfGreavesSquare

/-! Both endpoint counts only use odd indices on a rough half window. -/

namespace OppermannP2.HalfGreaves.OddEndpoints

open Finset
open LegendreP2.PrimeSquareDensity (allowance largeSquares smallPrimes)
open SievePointwise (halfSupport mem_halfSupport)
open scoped Classical

noncomputable section

def oddUpTo (T : ℕ) : Finset ℕ := (Icc 1 T).filter (fun m => m%2=1)

theorem oddUpTo_card (T : ℕ) : (oddUpTo T).card ≤ (T+1)/2 := by
  rw [← card_range ((T+1)/2)]
  apply card_le_card_of_injOn (fun m : ℕ => m/2)
  · intro m hm
    obtain ⟨interval, odd⟩ := mem_filter.mp hm
    have upper := (mem_Icc.mp interval).2
    apply mem_range.mpr
    change m/2 < (T+1)/2
    omega
  · intro m hm n hn equal
    have hmOdd := (mem_filter.mp hm).2
    have hnOdd := (mem_filter.mp hn).2
    change m/2=n/2 at equal
    omega

theorem halfSupport_mod_two {n a : ℕ} {z : ℝ} (zGT : (2:ℝ) < z) {m : ℕ}
    (member : m∈halfSupport n a z) : m%2=1 := by
  have nd : ¬2∣m := by
    intro divides
    have impossible := (mem_halfSupport.mp member).2 2 Nat.prime_two divides
    exact (not_le_of_gt zGT) (by simpa only [Nat.cast_ofNat] using impossible)
  by_contra notOdd
  exact nd (Nat.dvd_of_mod_eq_zero (by omega))

theorem smallPrimes_card_odd {z : ℝ} (zGT : (2:ℝ) < z) (T : ℕ) :
    (smallPrimes z T).card ≤ (T+1)/2 := by
  apply (card_le_card (t:=oddUpTo T) ?_).trans (oddUpTo_card T)
  intro p member
  obtain ⟨interval,prime,rough⟩ := mem_filter.mp member
  apply mem_filter.mpr
  refine ⟨interval,prime.eq_two_or_odd.resolve_left ?_⟩
  intro same
  exact (not_le_of_gt zGT) (by simpa only [same,Nat.cast_ofNat] using rough)

theorem largeSquares_card_odd {n T : ℕ} (cube : n^2+2*n < (T+1)^3) (S : Finset ℕ)
    (inside : ∀ m∈S, n^2 < m ∧ m < (n+1)^2) (odd : ∀ m∈S, m%2=1) :
    (largeSquares S T).card ≤ (T+1)/2 := by
  let L (d : ℕ) := S.filter (fun m => ∃ p : ℕ, m=d*p^2)
  have covered : largeSquares S T ⊆ (oddUpTo T).biUnion L := by
    intro m hm
    obtain ⟨hS,p,hp,d,hm⟩ := mem_filter.mp hm
    obtain ⟨low,high⟩ := inside m hS
    have dpos : 0 < d := by
      by_contra! invalid
      have zero : d=0 := by omega
      simp [zero] at hm
      omega
    have dmax : d≤T := by
      by_contra! tooLarge
      have cub : (T+1)^3 ≤ p^2*d := by
        simpa [pow_succ] using Nat.mul_le_mul (Nat.pow_le_pow_left hp 2) tooLarge
      have bound : m≤n^2+2*n := by nlinarith
      omega
    have parity : d%2=1 := by
      by_contra notOdd
      have d2 : 2∣d := Nat.dvd_of_mod_eq_zero (by omega)
      have m2 : 2∣m := by
        rw [hm]
        exact d2.trans (dvd_mul_left d (p^2))
      have zero := Nat.mod_eq_zero_of_dvd m2
      have one := odd m hS
      omega
    exact mem_biUnion.mpr ⟨d,mem_filter.mpr ⟨mem_Icc.mpr ⟨dpos,dmax⟩,parity⟩,
      mem_filter.mpr ⟨hS,p,hm.trans (mul_comm _ _)⟩⟩
  calc
    _ ≤ ((oddUpTo T).biUnion L).card := card_le_card covered
    _ ≤ ∑ d∈oddUpTo T, (L d).card := card_biUnion_le
    _ ≤ ∑ _d∈oddUpTo T, 1 := by
      apply sum_le_sum
      intro d hd
      apply card_le_one.mpr
      intro m hm m' hm'
      obtain ⟨hm,p,hp⟩ := mem_filter.mp hm
      obtain ⟨hm',q,hq⟩ := mem_filter.mp hm'
      have eq := LegendreP2.SquareLoss.same_cofactor (mem_Icc.mp (mem_filter.mp hd).1).1
        (hp ▸ inside m hm) (hq ▸ inside m' hm')
      simp [hp,hq,eq]
    _ ≤ (T+1)/2 := by simpa using oddUpTo_card T

private theorem allowance_sum_cardinals_of_squareCounts {T : ℕ} (S : Finset ℕ) (mass z : ℝ)
    (w : ℕ→ℝ) {M : ℝ} (hw : ∀ p∈smallPrimes z T, 0≤w p ∧ w p≤M)
    (counts : ∀ p∈smallPrimes z T,
      ((S.filter fun m => p^2∣m).card:ℝ) ≤ mass/(p:ℝ)^2+1) :
    ∑ m∈S, allowance S z T w M m ≤
      mass*(∑ p∈smallPrimes z T,w p/(p:ℝ)^2)+
      M*((largeSquares S T).card+(smallPrimes z T).card : ℕ) := by
  let P := smallPrimes z T
  let L := largeSquares S T
  have fil : S.filter (·∈L) = L := by ext m; simp [L,largeSquares]
  have large : (∑ m∈S, if m∈L then M else 0) = M*L.card := by
    rw [←sum_filter,fil,sum_const,nsmul_eq_mul,mul_comm]
  have weights : ∑ p∈P,w p ≤ M*P.card := by
    calc
      _ ≤ ∑ _p∈P,M := sum_le_sum fun p hp => (hw p hp).2
      _ = _ := by simp [mul_comm]
  have small : (∑ m∈S,∑ p∈P, if p^2∣m then w p else 0) ≤
      mass*(∑ p∈P,w p/(p:ℝ)^2)+∑ p∈P,w p := by
    rw [sum_comm]
    calc
      _ ≤ ∑ p∈P,w p*(mass/(p:ℝ)^2+1) := by
        apply sum_le_sum
        intro p hp
        rw [←sum_filter,sum_const,nsmul_eq_mul,mul_comm]
        exact mul_le_mul_of_nonneg_left (counts p hp) (hw p hp).1
      _ = _ := by
        rw [mul_sum,←sum_add_distrib]
        apply sum_congr rfl
        intro p _
        ring
  unfold allowance
  rw [sum_add_distrib]
  change (∑ m∈S, if m∈L then M else 0)+(∑ m∈S,∑ p∈P, if p^2∣m then w p else 0) ≤ _
  rw [large]
  push_cast
  dsimp only [P,L] at weights small ⊢
  linarith only [weights,small]

theorem allowance_sum_short_cardinals {a H T : ℕ} (S : Finset ℕ)
    (window : ∀ m∈S, a < m ∧ m≤a+H) (z : ℝ) (w : ℕ→ℝ) {M : ℝ}
    (hw : ∀ p∈smallPrimes z T, 0≤w p ∧ w p≤M) :
    ∑ m∈S, allowance S z T w M m ≤
      (H:ℝ)*(∑ p∈smallPrimes z T,w p/(p:ℝ)^2)+
      M*((largeSquares S T).card+(smallPrimes z T).card : ℕ) := by
  apply allowance_sum_cardinals_of_squareCounts S H z w hw
  intro p hp
  have prime : p.Prime := (mem_filter.mp hp).2.1
  simpa only [Nat.cast_pow] using
    OppermannP2.SieveSquareLoss.multiples_bound (pow_pos prime.pos 2) S window

theorem allowance_sum_short_odd {n a H T : ℕ} (cube : n^2+2*n < (T+1)^3) (S : Finset ℕ)
    (inside : ∀ m∈S, n^2 < m ∧ m < (n+1)^2) (window : ∀ m∈S, a < m ∧ m≤a+H)
    {z : ℝ} (zGT : (2:ℝ) < z) (odd : ∀ m∈S, m%2=1) (w : ℕ→ℝ) {M : ℝ}
    (hM : 0≤M) (hw : ∀ p∈smallPrimes z T, 0≤w p ∧ w p≤M) :
    ∑ m∈S, allowance S z T w M m ≤
      (H:ℝ)*(∑ p∈smallPrimes z T,w p/(p:ℝ)^2)+2*M*((T+1)/2 : ℕ) := by
  have counts := Nat.add_le_add (largeSquares_card_odd cube S inside odd) (smallPrimes_card_odd zGT T)
  have paid := mul_le_mul_of_nonneg_left (by exact_mod_cast counts :
    (((largeSquares S T).card+(smallPrimes z T).card : ℕ):ℝ) ≤
      ((((T+1)/2)+((T+1)/2) : ℕ):ℝ)) hM
  have bound := (allowance_sum_short_cardinals S window z w hw).trans (add_le_add le_rfl paid)
  push_cast at bound
  linarith only [bound]

theorem allowance_sum_short_odd_even {n a H T : ℕ} (cube : n^2+2*n < (T+1)^3) (S : Finset ℕ)
    (inside : ∀ m∈S, n^2 < m ∧ m < (n+1)^2) (window : ∀ m∈S, a < m ∧ m≤a+H)
    {z : ℝ} (zGT : (2:ℝ) < z) (odd : ∀ m∈S, m%2=1) (even : Even T) (w : ℕ→ℝ) {M : ℝ}
    (hM : 0≤M) (hw : ∀ p∈smallPrimes z T, 0≤w p ∧ w p≤M) :
    ∑ m∈S, allowance S z T w M m ≤
      (H:ℝ)*(∑ p∈smallPrimes z T,w p/(p:ℝ)^2)+M*T := by
  obtain ⟨half,same⟩ := even
  have exactCount : 2*((T+1)/2)=T := by omega
  have exactCountReal : 2*(((T+1)/2 : ℕ):ℝ)=(T:ℝ) := by exact_mod_cast exactCount
  have bound := allowance_sum_short_odd cube S inside window zGT odd w hM hw
  rw [show 2*M*((T+1)/2 : ℕ) = M*(2*(((T+1)/2 : ℕ):ℝ)) by ring,exactCountReal] at bound
  exact bound

/-- Within an odd support the two possible residues of a square multiple
collapse to one class modulo twice the square. -/
theorem odd_square_multiples_bound {a H p : ℕ} (primePos : 0 < p) (S : Finset ℕ)
    (window : ∀ m∈S,a < m ∧ m≤a+H) (odd : ∀ m∈S,m%2=1) :
    ((S.filter fun m => p^2∣m).card:ℝ) ≤ ((H:ℝ)/2)/(p:ℝ)^2+1 := by
  let shift : ℕ ↪ ℕ := ⟨fun m => m+p^2, by intro m m' equal; dsimp at equal; omega⟩
  let moved := (S.filter fun m => p^2∣m).map shift
  have geometry : ∀ m∈moved,a+p^2 < m ∧ m≤a+p^2+H := by
    intro m hm
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hm
    obtain ⟨left,right⟩ := window x (mem_filter.mp hx).1
    change a+p^2 < x+p^2 ∧ x+p^2≤a+p^2+H
    omega
  have divisible : moved.filter (fun m => 2*p^2∣m) = moved := by
    apply filter_eq_self.mpr
    intro m hm
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hm
    obtain ⟨inside,k,eq⟩ := mem_filter.mp hx
    have kOdd : k%2=1 := by
      by_contra kNotOdd
      have kEven : 2∣k := Nat.dvd_of_mod_eq_zero (by omega)
      have xEven : 2∣x := by
        rw [eq]
        exact kEven.trans (dvd_mul_left k (p^2))
      have zero := Nat.mod_eq_zero_of_dvd xEven
      have one := odd x inside
      omega
    obtain ⟨l,even⟩ := Nat.dvd_of_mod_eq_zero (show (k+1)%2=0 by omega)
    refine ⟨l,?_⟩
    change x+p^2=(2*p^2)*l
    calc
      _ = p^2*(k+1) := by rw [eq]; ring
      _ = _ := by rw [even]; ring
  have bound := OppermannP2.SieveSquareLoss.multiples_bound (d:=2*p^2)
    (by positivity) moved geometry
  rw [divisible] at bound
  unfold moved at bound
  rw [card_map] at bound
  push_cast at bound
  simpa only [div_div] using bound

theorem allowance_sum_short_odd_even_reciprocal {n a H T : ℕ}
    (cube : n^2+2*n < (T+1)^3) (S : Finset ℕ)
    (inside : ∀ m∈S,n^2 < m ∧ m < (n+1)^2) (window : ∀ m∈S,a < m ∧ m≤a+H)
    {z : ℝ} (zGT : (2:ℝ) < z) (odd : ∀ m∈S,m%2=1) (even : Even T) (w : ℕ→ℝ) {M : ℝ}
    (hM : 0≤M) (hw : ∀ p∈smallPrimes z T, 0≤w p ∧ w p≤M) :
    ∑ m∈S, allowance S z T w M m ≤
      ((H:ℝ)/2)*(∑ p∈smallPrimes z T,w p/(p:ℝ)^2)+M*T := by
  have base := allowance_sum_cardinals_of_squareCounts S ((H:ℝ)/2) z w hw
    (fun p hp => odd_square_multiples_bound (mem_filter.mp hp).2.1.pos S window odd)
  have counts := Nat.add_le_add (largeSquares_card_odd cube S inside odd) (smallPrimes_card_odd zGT T)
  obtain ⟨half,same⟩ := even
  have total : (largeSquares S T).card+(smallPrimes z T).card≤T := by omega
  exact base.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (by exact_mod_cast total) hM))

#print axioms halfSupport_mod_two
#print axioms smallPrimes_card_odd
#print axioms largeSquares_card_odd
#print axioms allowance_sum_short_odd_even
#print axioms allowance_sum_short_odd_even_reciprocal

end
end OppermannP2.HalfGreaves.OddEndpoints
