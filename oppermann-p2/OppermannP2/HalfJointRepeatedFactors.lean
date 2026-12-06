import OppermannP2.HalfJointCriterion

namespace OppermannP2.HalfJoint

open Finset LegendreP2 LegendreP2.Joint
open LegendreP2.Greaves (score)

private theorem ordered_pair_marks {a b : ℕ} {τ : ℕ → ℝ} {J Y : ℝ}
    (ab : a < b) (ha : τ a < Y) (rough : J-2*Y ≤ τ a) :
    ∑ p ∈ ({a,b} : Finset ℕ), mark {a,b} τ J Y p =
      Y-τ a+min (max 0 (Y-τ b)) (τ a-(J-2*Y)) := by
  classical
  have noPaid {p : ℕ} (hp : p ≤ b) : ¬ paidBefore {a,b} τ (J-Y) p := by
    rintro ⟨q,hq,r,hr,qr,rp,_⟩
    simp only [mem_insert,mem_singleton] at hq hr
    rcases hq with rfl|rfl <;> rcases hr with rfl|rfl <;> omega
  have first : ({a,b} : Finset ℕ).filter (· < a) = ∅ := by
    apply filter_eq_empty_iff.mpr
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl <;> omega
  have second : ({a,b} : Finset ℕ).filter (· < b) = {a} := by
    ext p
    simp only [mem_filter,mem_insert,mem_singleton]
    constructor
    · rintro ⟨rfl|rfl,less⟩
      · rfl
      · omega
    · rintro rfl
      exact ⟨Or.inl rfl,ab⟩
  rw [sum_pair ab.ne,mark,ite_eq_right (noPaid ab.le),Greaves.charge,ite_eq_left ha,first,prod_empty,mul_one]
  rw [mark,ite_eq_right (noPaid le_rfl),Greaves.charge,second,prod_singleton]
  by_cases hb : τ b < Y
  · rw [ite_eq_left hb,max_eq_right (sub_nonneg.mpr hb.le),mul_min_of_nonneg _ _ (by linarith),mul_one]
    field_simp [show Y-τ b ≠ 0 by linarith]
  · rw [ite_eq_right hb,max_eq_left (by linarith only [le_of_not_gt hb])]
    rw [min_eq_left (sub_nonneg.mpr rough),add_zero]

private theorem ordered_algebra {a b V Y : ℝ} (haV : V ≤ a) :
    (Y-V)-(Y-a+min (max 0 (Y-b)) (a-V)) =
      max 0 (min (a-V) (a+b-Y-V)) := by
  by_cases above : Y ≤ b
  · rw [max_eq_left (by linarith),min_eq_left (by linarith),
      min_eq_left (by linarith),max_eq_right (by linarith)]
    ring
  · rw [max_eq_right (by linarith only [lt_of_not_ge above])]
    by_cases paid : a+b ≤ Y+V
    · rw [min_eq_right (by linarith),max_eq_left (by exact (min_le_right _ _).trans (by linarith))]
      ring
    · rw [min_eq_left (by linarith),min_eq_right (by linarith only [lt_of_not_ge above]),
        max_eq_right (by linarith only [lt_of_not_ge paid])]
      ring

/-- A bad integer of the form p²q pays all but at most half of the
basic sieve allowance. When p is large the remaining charge is smaller. -/
theorem repeated_prime_pair {p q : ℕ} (pp : p.Prime) (qp : q.Prime)
    (distinct : p ≠ q) {V Y : ℝ} (hp : V ≤ score p) (hq : V < score q)
    (size : 2*score p+score q ≤ 2*Y+V) :
    Y-V-marked (2*Y+V) Y (p^2*q) ≤ min (score p-V) (Y-score p) := by
  have pY : score p < Y := by linarith only [hq,size]
  have factors : (p^2*q).primeFactors = {p,q} := by
    rw [Nat.primeFactors_mul (pow_ne_zero _ pp.ne_zero) qp.ne_zero,
      Nat.primeFactors_prime_pow (by decide) pp,qp.primeFactors]
    ext a
    simp
  rw [marked,factors]
  rcases lt_or_gt_of_ne distinct with pq | qpOrd
  · rw [ordered_pair_marks pq pY (by linarith only [hp])]
    have normalized : 2*Y+V-2*Y=V := by ring
    rw [normalized,ordered_algebra hp]
    apply max_le
    · exact le_min (by linarith only [hp]) (by linarith only [pY])
    · apply le_min (min_le_left _ _)
      exact (min_le_right _ _).trans (by linarith only [size])
  · have orderedScores := Greaves.score_mono (show (0:ℝ) < q by exact_mod_cast qp.pos)
      (show (q:ℝ) ≤ p by exact_mod_cast qpOrd.le)
    have qY := orderedScores.trans_lt pY
    rw [show ({p,q} : Finset ℕ) = {q,p} by exact Finset.pair_comm _ _,
      ordered_pair_marks qpOrd qY (by linarith only [hq])]
    have normalized : 2*Y+V-2*Y=V := by ring
    rw [normalized,ordered_algebra hq.le]
    apply max_le
    · exact le_min (by linarith only [hp]) (by linarith only [pY])
    · apply le_min
      · exact (min_le_left _ _).trans (by linarith only [orderedScores])
      · exact (min_le_right _ _).trans (by linarith only [size])

/-- With two or fewer distinct factors, removing cubes and squares leaves only
the repeated-prime shape that needs a square endpoint charge. -/
theorem cube_free_nonsquare_repeated_prime {m : ℕ} (positive : m ≠ 0)
    (few : m.primeFactors.card ≤ 2) (repeated : ¬ Squarefree m)
    (noSquare : ¬ ∃ d : ℕ, m=d^2)
    (noCube : ∀ p : ℕ, p.Prime → ¬ p^3 ∣ m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ m=p^2*q := by
  classical
  rw [Nat.squarefree_iff_prime_squarefree] at repeated
  push Not at repeated
  obtain ⟨p,pp,pdiv⟩ := repeated
  have pm := pp.mem_primeFactors ((dvd_mul_right p p).trans pdiv) positive
  have lower : 2 ≤ m.factorization p :=
    (pp.pow_dvd_iff_le_factorization positive).mp (by simpa only [pow_two] using pdiv)
  have upper {q : ℕ} (qp : q.Prime) : m.factorization q < 3 :=
    Nat.lt_of_not_ge (mt (qp.pow_dvd_iff_le_factorization positive).mpr (noCube q qp))
  have pExp : m.factorization p = 2 := by have := upper pp; omega
  have other : ∃ q ∈ m.primeFactors, q ≠ p := by
    by_contra! all
    have single : m.primeFactors = {p} := by
      ext q
      simp only [mem_singleton]
      exact ⟨all q,fun h => h ▸ pm⟩
    have prod := Nat.prod_primeFactors_pow_factorization positive
    rw [single,prod_singleton,pExp] at prod
    exact noSquare ⟨p,prod⟩
  obtain ⟨q,qm,qpNe⟩ := other
  have qp := Nat.prime_of_mem_primeFactors qm
  have factors : ({p,q} : Finset ℕ) = m.primeFactors := by
    refine eq_of_subset_of_card_le (insert_subset pm (singleton_subset_iff.mpr qm)) ?_
    simpa only [card_pair qpNe.symm] using few
  have qOne : 1 ≤ m.factorization q := (qp.pow_dvd_iff_le_factorization positive).mp
    (by simpa only [pow_one] using Nat.dvd_of_mem_primeFactors qm)
  have qBelow := upper qp
  have prod := Nat.prod_primeFactors_pow_factorization positive
  rw [←factors,prod_pair qpNe.symm,pExp] at prod
  by_cases qTwo : m.factorization q = 2
  · rw [qTwo,←mul_pow] at prod
    exact (noSquare ⟨p*q,prod⟩).elim
  · rw [show m.factorization q = 1 by omega,pow_one] at prod
    exact ⟨p,q,pp,qp,qpNe.symm,prod⟩


open LegendreP2.PrimeSquareDensity (smallPrimes)
open SievePointwise (halfSupport mem_halfSupport squarefree_isP2_of_length)
open HalfGreaves (peakWeight peak_nonneg peak_le_two)
open scoped Classical
noncomputable section

private theorem marks_of_three {m : ℕ} {J Y : ℝ} (big : 0 < m) (many : 3 ≤ m.primeFactors.card)
    (hy : 0 ≤ Y) (height : score m ≤ J) (rough : ∀ p ∈ m.primeFactors, J-2*Y ≤ score p) :
    3*Y-J ≤ marked J Y m := by
  apply mark_threshold many hy _ rough
  · unfold score
    rw [←mul_sum,←Real.logb_prod m.primeFactors (fun p : ℕ => (p:ℝ))]
    · rw [←prod_natCast m.primeFactors (fun p : ℕ => p)]
      have dvd := Nat.prod_primeFactors_dvd m
      exact (Greaves.score_mono (by exact_mod_cast Nat.pos_of_dvd_of_pos dvd big)
        (by exact_mod_cast Nat.le_of_dvd big dvd)).trans height
    · intro p hp
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
  · intro q hq p _ comp
    exact Greaves.score_mono (by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).pos)
      (by exact_mod_cast comp)

private theorem not_square_between_squares {n m : ℕ} (lo : n^2 < m) (hi : m < (n+1)^2) :
    ¬ ∃ d : ℕ, m=d^2 := by
  rintro ⟨d,rfl⟩
  by_cases below : d ≤ n
  · exact (not_le_of_gt lo) (Nat.pow_le_pow_left below _)
  · exact (not_le_of_gt hi) (Nat.pow_le_pow_left (by omega : n+1 ≤ d) _)

private theorem powerDebit_sum {a H d T : ℕ} {z M : ℝ} 
    (S : Finset ℕ) (window : ∀ m ∈ S, a < m ∧ m ≤ a+H) (w : ℕ → ℝ)
    (hw : ∀ p ∈ smallPrimes z T, 0 ≤ w p ∧ w p ≤ M) :
    (∑ m ∈ S, ∑ p ∈ smallPrimes z T, if p^d∣m then w p else 0) ≤ (H:ℝ)*(∑ p ∈ smallPrimes z T, w p / (p:ℝ)^d) +
        M*((smallPrimes z T).card:ℝ) := by
  rw [sum_comm]
  calc
    _ ≤ ∑ p ∈ smallPrimes z T, w p*((H:ℝ)/(p:ℝ)^d+1) := by
      apply sum_le_sum
      intro p hp
      have pp : p.Prime := (mem_filter.mp hp).2.1
      rw [←sum_filter,sum_const,nsmul_eq_mul,mul_comm]
      apply mul_le_mul_of_nonneg_left _ (hw p hp).1
      simpa only [Nat.cast_pow] using SieveSquareLoss.multiples_bound (pow_pos pp.pos d) S window
    _ = (H:ℝ)*(∑ p ∈ smallPrimes z T, w p/(p:ℝ)^d)+∑ p ∈ smallPrimes z T,w p := by
      rw [mul_sum,←sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring
    _ ≤ _ := by
      apply add_le_add_right
      have endpoint := sum_le_sum fun p hp => (hw p hp).2
      simpa only [sum_const,nsmul_eq_mul,mul_comm] using endpoint

/-- The exceptional large repeated squares whose cofactor is prime. -/
def largeRepeatedPairs (S : Finset ℕ) (T : ℕ) : Finset ℕ :=
  S.filter fun m => ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ T < p ∧ m=p^2*q

/-- The exceptional large cube divisors. -/
def largePrimeCubes (S : Finset ℕ) (T : ℕ) : Finset ℕ :=
  S.filter fun m => ∃ p : ℕ, p.Prime ∧ T < p ∧ p^3∣m

theorem large_repeated_pair_count {n T : ℕ} (S : Finset ℕ)
    (height : n^2+2*n < (T+1)^3)
    (inside : ∀ m ∈ S, n^2 < m ∧ m < (n+1)^2) {z : ℝ}
    (rough : ∀ m ∈ S, ∀ q : ℕ, q.Prime → q∣m → z ≤ q) :
    (largeRepeatedPairs S T).card ≤ (smallPrimes z T).card := by
  let fiber (q : ℕ) := S.filter (fun m => ∃ p : ℕ, m=q*p^2)
  have covered : largeRepeatedPairs S T ⊆ (smallPrimes z T).biUnion fiber := by
    intro m hm
    obtain ⟨mem,p,q,_,qp,large,product⟩ := mem_filter.mp hm
    have qSmall : q ≤ T := by
      by_contra! big
      have cube : (T+1)^3 ≤ p^2*q := by
        simpa only [pow_succ] using Nat.mul_le_mul (Nat.pow_le_pow_left large 2) big
      have upper := (inside m mem).2
      nlinarith only [upper, product, height, cube]
    have qDiv : q∣m := product ▸ dvd_mul_left q (p^2)
    exact mem_biUnion.mpr ⟨q,mem_filter.mpr ⟨mem_Icc.mpr ⟨qp.pos,qSmall⟩,qp,
      rough m mem q qp qDiv⟩,mem_filter.mpr ⟨mem,p,product.trans (mul_comm _ _)⟩⟩
  calc
    _ ≤ ((smallPrimes z T).biUnion fiber).card := card_le_card covered
    _ ≤ ∑ q ∈ smallPrimes z T, (fiber q).card := card_biUnion_le
    _ ≤ ∑ _q ∈ smallPrimes z T, 1 := by
      apply sum_le_sum
      intro q hq
      apply card_le_one.mpr
      intro a ha b hb
      obtain ⟨ha,p,hp⟩ := mem_filter.mp ha
      obtain ⟨hb,r,hr⟩ := mem_filter.mp hb
      have eq := LegendreP2.SquareLoss.same_cofactor (mem_filter.mp hq).2.1.pos
        (hp ▸ inside a ha) (hr ▸ inside b hb)
      simp [hp,hr,eq]
    _ = (smallPrimes z T).card := by simp

private theorem same_cube_cofactor {n p r q : ℕ} (positive : 0 < q)
    (left : n^2 < q*p^3 ∧ q*p^3 < (n+1)^2)
    (right : n^2 < q*r^3 ∧ q*r^3 < (n+1)^2) : p = r := by
  have cannot {p r : ℕ} (order : p < r)
      (low : n^2 < q*p^3) (high : q*r^3 < (n+1)^2) : False := by
    have hp : 1 ≤ p := by by_contra! small; interval_cases p; simp at low
    have grows : q*p^3 ≤ (q*p^2)^2 := by
      calc
        _ = (q*p^3)*1 := (mul_one _).symm
        _ ≤ (q*p^3)*(q*p) := Nat.mul_le_mul_left _ (Nat.mul_pos positive hp)
        _ = _ := by ring
    have above : n < q*p^2 := by
      by_contra! small
      exact (not_le_of_gt low) (grows.trans (Nat.pow_le_pow_left small 2))
    have step : q*p^3+2*(q*p^2)+1 ≤ q*(p+1)^3 := by
      nlinarith only [Nat.one_le_iff_ne_zero.mpr positive.ne', Nat.zero_le (q*p^2),
        Nat.zero_le (q*p), show q ≥ 1 by omega]
    have farther := Nat.mul_le_mul_left q (Nat.pow_le_pow_left order 3)
    nlinarith only [low,above,step,farther,high]
  rcases lt_trichotomy p r with lt|eq|gt
  · exact (cannot lt left.1 right.2).elim
  · exact eq
  · exact (cannot gt right.1 left.2).elim

theorem large_cube_count {n T : ℕ} (S factors : Finset ℕ)
    (height : n^2+2*n < (T+1)^4)
    (inside : ∀ m ∈ S, n^2 < m ∧ m < (n+1)^2)
    (allowed : ∀ m ∈ S, ∀ q : ℕ, 0 < q → q ≤ T → q∣m → q ∈ factors) :
    (largePrimeCubes S T).card ≤ factors.card := by
  let fiber (q : ℕ) := S.filter (fun m => 0 < q ∧ ∃ p : ℕ, m=q*p^3)
  have covered : largePrimeCubes S T ⊆ factors.biUnion fiber := by
    intro m hm
    obtain ⟨mem,p,_,large,q,product⟩ := mem_filter.mp hm
    have qPos : 0 < q := by
      have lower := (inside m mem).1
      by_contra! empty
      have zero : q=0 := by omega
      simp [zero] at product
      omega
    have qSmall : q ≤ T := by
      by_contra! big
      have fourth : (T+1)^4 ≤ p^3*q := by
        simpa only [pow_succ] using Nat.mul_le_mul (Nat.pow_le_pow_left large 3) big
      have upper := (inside m mem).2
      nlinarith only [upper,product,height,fourth]
    have qDiv : q∣m := product ▸ dvd_mul_left q (p^3)
    exact mem_biUnion.mpr ⟨q,allowed m mem q qPos qSmall qDiv,
      mem_filter.mpr ⟨mem,qPos,p,product.trans (mul_comm _ _)⟩⟩
  calc
    _ ≤ (factors.biUnion fiber).card := card_le_card covered
    _ ≤ ∑ q ∈ factors, (fiber q).card := card_biUnion_le
    _ ≤ ∑ _q ∈ factors, 1 := by
      apply sum_le_sum
      intro q _
      apply card_le_one.mpr
      intro a ha b hb
      obtain ⟨ha,positive,p,hp⟩ := mem_filter.mp ha
      obtain ⟨hb,_,r,hr⟩ := mem_filter.mp hb
      have eq := same_cube_cofactor positive (hp ▸ inside a ha) (hr ▸ inside b hb)
      simp [hp,hr,eq]
    _ = factors.card := by simp

/-- Keep the actual tent mass of the (P_2) witnesses, the bulk square allowance,
and the count of prime cofactors for the exceptional repeated squares. -/
theorem net_le_repeated_charges_sub_p2_mass {n a T₂ T₃ : ℕ} {z V Y L : ℝ}
    (hn : 2 ≤ n) (hz : 0 < z) (hy : V ≤ Y) (yNonneg : 0 ≤ Y) (start : V < score z)
    (height : score (n^2+2*n:ℕ) ≤ 2*Y+V)
    (inside : ∀ m ∈ halfSupport n a z, n^2 < m ∧ m < (n+1)^2)
    (lowerScore : ∀ p:ℕ, p.Prime → T₂ < p → L ≤ score p) :
    let S := halfSupport n a z
    let H := 2*halfRadius n
    netMass n a z (2*Y+V) Y - (Y-V)*p2TentMass n a z ≤
      2*H*squareSum z (2*Y+V) Y T₂ + (Y-V)*(smallPrimes z T₂).card +
        2*max 0 (Y-L)*(largeRepeatedPairs S T₂).card +
      2*(Y-V)*H*(∑ p ∈ smallPrimes z T₃, 1/(p:ℝ)^3) +
        2*(Y-V)*((smallPrimes z T₃).card+(largePrimeCubes S T₃).card) := by
  intro S H
  let J := 2*Y+V
  let rebateMass := Y-V
  let w := fun p : ℕ => min (2*squareWeight J Y (score p)) rebateMass
  let b := 2*max 0 (Y-L)
  have rebate : J-2*Y=V := by dsimp [J]; ring
  have full : 3*Y-J=rebateMass := by dsimp [J,rebateMass]; ring
  have nonneg : 0 ≤ rebateMass := sub_nonneg.mpr hy
  have bNonneg : 0 ≤ b := by dsimp [b]; positivity
  have wBound (p : ℕ) : 0 ≤ w p ∧ w p ≤ rebateMass := by
    refine ⟨le_min ?_ nonneg,min_le_right _ _⟩
    exact mul_nonneg (by norm_num) (le_max_left ..)
  have window (m : ℕ) (hm : m ∈ S) : a < m ∧ m ≤ a+H :=
    ⟨(mem_halfSupport.mp hm).1.1,(mem_halfSupport.mp hm).1.2.le⟩
  have size (m : ℕ) (hm : m ∈ S) : score m ≤ J := by
    have natBound : m ≤ n^2+2*n := by nlinarith only [(inside m hm).2]
    have pos : 0 < m := (Nat.zero_le _).trans_lt (inside m hm).1
    exact (Greaves.score_mono (by exact_mod_cast pos) (by exact_mod_cast natBound)).trans height
  have rough (m : ℕ) (hm : m ∈ S) (p : ℕ) (hp : p ∈ m.primeFactors) : V < score p :=
    start.trans_le (Greaves.score_mono hz ((mem_halfSupport.mp hm).2 p
      (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)))
  let sqSmall := fun m : ℕ => ∑ p ∈ smallPrimes z T₂, if p^2∣m then w p else 0
  let sqLarge := fun m : ℕ => if m ∈ largeRepeatedPairs S T₂ then b else 0
  let cbSmall := fun m : ℕ => ∑ p ∈ smallPrimes z T₃, if p^3∣m then 2*rebateMass else 0
  let cbLarge := fun m : ℕ => if m ∈ largePrimeCubes S T₃ then 2*rebateMass else 0
  have sqS (m : ℕ) : 0 ≤ sqSmall m :=
    sum_nonneg fun p _ => ite_nonneg (wBound p).1 le_rfl
  have sqL (m : ℕ) : 0 ≤ sqLarge m := ite_nonneg bNonneg le_rfl
  have cbS (m : ℕ) : 0 ≤ cbSmall m :=
    sum_nonneg fun _ _ => ite_nonneg (by positivity) le_rfl
  have cbL (m : ℕ) : 0 ≤ cbLarge m := ite_nonneg (by positivity) le_rfl
  have pointWithoutP2 (m : ℕ) (hm : m ∈ S) (absent : ¬ IsP2 m) :
      rebateMass*peakWeight n a m-peakWeight n a m*marked J Y m ≤ sqSmall m+sqLarge m+cbSmall m+cbLarge m := by
    have pm : 0 < m := (Nat.zero_le _).trans_lt (inside m hm).1
    have mk (p : ℕ) (hp : p ∈ m.primeFactors) : J-2*Y ≤ score p := rebate ▸ (rough m hm p hp).le
    have g0 := peak_nonneg n a m
    have g2 := peak_le_two n a m
    have allowance (u : ℝ) (hu : 0 ≤ u) (hs : rebateMass-marked J Y m ≤ u) :
        rebateMass*peakWeight n a m-peakWeight n a m*marked J Y m ≤ 2*u := by
      nlinarith only [mul_le_mul_of_nonneg_left hs g0,mul_le_mul_of_nonneg_right g2 hu]
    by_cases many : 3 ≤ m.primeFactors.card
    · have paid := marks_of_three pm many yNonneg (size m hm) mk
      have whole := allowance 0 le_rfl (by linarith only [paid,full])
      linarith only [whole,sqS m,sqL m,cbS m,cbL m]
    · by_cases sf : Squarefree m
      · have m1 : 1 < m := (Nat.one_le_pow 2 n (by omega)).trans_lt (inside m hm).1
        have length : m.primeFactors.card=m.primeFactorsList.length :=
          List.toFinset_card_of_nodup sf.nodup_primeFactorsList
        exact (absent (squarefree_isP2_of_length m1 sf (by omega))).elim
      · by_cases cube : ∃ p : ℕ, p.Prime ∧ p^3∣m
        · obtain ⟨p,pp,pCube⟩ := cube
          have paid : 0 ≤ marked J Y m := sum_nonneg fun q _ => mark_nonneg mk q
          have bound := allowance rebateMass nonneg (sub_le_self _ paid)
          by_cases small : p ≤ T₃
          · have pdiv := (dvd_pow_self p (by decide : 3 ≠ 0)).trans pCube
            have ps : p ∈ smallPrimes z T₃ :=
              mem_filter.mpr ⟨mem_Icc.mpr ⟨pp.pos,small⟩,pp,(mem_halfSupport.mp hm).2 p pp pdiv⟩
            have item : 2*rebateMass ≤ cbSmall m := by
              have bound := single_le_sum (f:=fun q => if q^3∣m then 2*rebateMass else 0)
                (fun _ _ => ite_nonneg (by positivity) le_rfl) ps
              rwa [ite_eq_left pCube] at bound
            linarith only [bound,item,sqS m,sqL m,cbL m]
          · have pLarge : m ∈ largePrimeCubes S T₃ :=
              mem_filter.mpr ⟨hm,p,pp,lt_of_not_ge small,pCube⟩
            have item : cbLarge m=2*rebateMass := by simp only [cbLarge,ite_eq_left pLarge]
            linarith only [bound,item,sqS m,sqL m,cbS m]
        · push Not at cube
          obtain ⟨p,q,pp,qp,ne,product⟩ := cube_free_nonsquare_repeated_prime pm.ne'
            (by omega) sf (not_square_between_squares (inside m hm).1 (inside m hm).2) cube
          have pdiv : p∣m := (dvd_pow_self p (by decide : 2 ≠ 0)).trans (product ▸ dvd_mul_right (p^2) q)
          have qdiv : q∣m := product ▸ dvd_mul_left q (p^2)
          have pF := pp.mem_primeFactors pdiv pm.ne'
          have qF := qp.mem_primeFactors qdiv pm.ne'
          have scoreProduct : score m = 2*score p+score q := by
            rw [product,Nat.cast_mul,Nat.cast_pow]
            unfold score
            have pNonzero : (p:ℝ) ≠ 0 := by exact_mod_cast pp.ne_zero
            rw [Real.logb_mul (pow_ne_zero 2 pNonzero) (by exact_mod_cast qp.ne_zero),
              Real.logb_pow]
            push_cast
            ring
          have totalScore : 2*score p+score q ≤ 2*Y+V := scoreProduct ▸ size m hm
          have refined := product ▸ repeated_prime_pair pp qp ne (rough m hm p pF).le
            (rough m hm q qF) totalScore
          by_cases small : p ≤ T₂
          · have ps : p ∈ smallPrimes z T₂ :=
              mem_filter.mpr ⟨mem_Icc.mpr ⟨pp.pos,small⟩,pp,(mem_halfSupport.mp hm).2 p pp pdiv⟩
            have pSq : p^2∣m := product ▸ dvd_mul_right (p^2) q
            have item : w p ≤ sqSmall m := by
              have bound := single_le_sum (f:=fun q => if q^2∣m then w q else 0)
                (fun q _ => ite_nonneg (wBound q).1 le_rfl) ps
              rwa [ite_eq_left pSq] at bound
            have half : rebateMass-marked J Y m ≤ rebateMass/2 := by
              dsimp only [J,rebateMass]
              have one := refined.trans (min_le_left _ _)
              have two := refined.trans (min_le_right _ _)
              linarith only [one,two]
            have bulk := allowance (squareWeight J Y (score p)) (le_max_left ..)
              (by rw [←full]; exact refund_of_prime pF mk)
            have endpt := allowance (rebateMass/2) (by positivity) half
            have debit : rebateMass*peakWeight n a m-peakWeight n a m*marked J Y m ≤ w p := by
              exact le_min bulk (endpt.trans_eq (by ring))
            linarith only [debit,item,sqL m,cbS m,cbL m]
          · have pLarge : m ∈ largeRepeatedPairs S T₂ :=
              mem_filter.mpr ⟨hm,p,q,pp,qp,lt_of_not_ge small,product⟩
            have item : sqLarge m=b := by simp only [sqLarge,ite_eq_left pLarge]
            have bound : rebateMass-marked J Y m ≤ max 0 (Y-L) := by
              have r := (refined.trans (min_le_right _ _)).trans
                (sub_le_sub_left (lowerScore p pp (lt_of_not_ge small)) Y)
              exact r.trans (le_max_right ..)
            have debit := allowance _ (le_max_left ..) bound
            dsimp only [b] at item
            linarith only [debit,item,sqS m,cbS m,cbL m]
  have pSum := powerDebit_sum (d:=2) (T:=T₂) (z:=z) S window w (fun p _ => wBound p)
  have wSum : (∑ p ∈ smallPrimes z T₂,w p/(p:ℝ)^2) ≤ 2*squareSum z J Y T₂ := by
    unfold squareSum
    rw [mul_sum]
    apply sum_le_sum
    intro p _
    rw [←mul_div_assoc]
    exact div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)
  have squareSmall : (∑ m ∈ S,sqSmall m) ≤ 2*H*squareSum z J Y T₂+rebateMass*(smallPrimes z T₂).card := by
    have bound := mul_le_mul_of_nonneg_left wSum (by positivity : 0 ≤ (H:ℝ))
    dsimp only [sqSmall]
    linarith only [pSum,bound]
  have squareLarge : (∑ m ∈ S,sqLarge m)=b*(largeRepeatedPairs S T₂).card := by
    have fil : S.filter (· ∈ largeRepeatedPairs S T₂)=largeRepeatedPairs S T₂ := by
      ext m
      simp [largeRepeatedPairs]
    rw [←sum_filter,fil,sum_const,nsmul_eq_mul,mul_comm]
  have cSum := powerDebit_sum (d:=3) S window (fun _=>2*rebateMass)
    (z:=z) (M:=2*rebateMass) (T:=T₃) (fun _ _=>⟨by positivity,le_rfl⟩)
  have cbNorm : (∑ p ∈ smallPrimes z T₃,2*rebateMass/(p:ℝ)^3) =
      2*rebateMass*(∑ p ∈ smallPrimes z T₃,1/(p:ℝ)^3) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro p _
    ring
  rw [cbNorm] at cSum
  have cubeLarge : (∑ m ∈ S,cbLarge m)=2*rebateMass*(largePrimeCubes S T₃).card := by
    have fil : S.filter (· ∈ largePrimeCubes S T₃)=largePrimeCubes S T₃ := by
      ext m
      simp [largePrimeCubes]
    rw [←sum_filter,fil,sum_const,nsmul_eq_mul,mul_comm]
  have point (m : ℕ) (hm : m ∈ S) :
      rebateMass*peakWeight n a m-peakWeight n a m*marked J Y m ≤
        sqSmall m+sqLarge m+cbSmall m+cbLarge m+
          (if IsP2 m then rebateMass*peakWeight n a m else 0) := by
    by_cases p2 : IsP2 m
    · rw [ite_eq_left p2]
      have paid : 0 ≤ marked J Y m := sum_nonneg fun p _ =>
        mark_nonneg (fun q hq => rebate ▸ (rough m hm q hq).le) p
      linarith only [mul_nonneg (peak_nonneg n a m) paid,sqS m,sqL m,cbS m,cbL m]
    · simpa only [ite_eq_right p2,add_zero] using pointWithoutP2 m hm p2
  have total := sum_le_sum point
  have p2_sum :
      (∑ m ∈ S, if IsP2 m then rebateMass*peakWeight n a m else 0) =
        rebateMass*p2TentMass n a z := by
    unfold p2TentMass
    rw [←sum_filter,mul_sum]
  rw [sum_sub_distrib,←mul_sum,sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,
    squareLarge,cubeLarge,p2_sum] at total
  unfold netMass
  rw [full]
  dsimp only [J,rebateMass,b,cbSmall,S,H] at *
  push_cast at total squareSmall cSum ⊢
  nlinarith only [total,squareSmall,cSum]

/-- The large primes in the cube charge are dominated by a telescoping
sum over all integers above the roughness threshold. -/
theorem reciprocal_cube_tail (S : Finset ℕ) {z : ℕ} (large : 2 ≤ z)
    (rough : ∀ p ∈ S, z ≤ p) :
    (∑ p ∈ S, 1/(p:ℝ)^3) ≤ 1/(2*((z:ℝ)-1)^2) := by
  let K := max z (S.sup id+1)
  let f (p : ℕ) := 1/(2*((p:ℝ)-1)^2)
  have incl : S ⊆ Ico z K := by
    intro p hp
    have limit : p ≤ S.sup id := le_sup (f:=id) hp
    exact mem_Ico.mpr ⟨rough p hp,(Nat.lt_succ_of_le limit).trans_le (le_max_right ..)⟩
  have step (p : ℕ) (hp : z ≤ p) : 1/(p:ℝ)^3 ≤ f p-f (p+1) := by
    have pp : (2:ℝ) ≤ p := by exact_mod_cast large.trans hp
    have pos : (0:ℝ) < p := by linarith
    have prev : (0:ℝ) < (p:ℝ)-1 := by linarith
    dsimp only [f]
    push_cast
    have ident : (1:ℝ)/(2*((p:ℝ)+1-1)^2) = 1/(2*(p:ℝ)^2) := by ring
    rw [ident]
    have diff : 1/(2*((p:ℝ)-1)^2)-1/(2*(p:ℝ)^2) =
        (2*(p:ℝ)-1)/(2*(p:ℝ)^2*((p:ℝ)-1)^2) := by
      field_simp [pos.ne',prev.ne']
      ring
    have denominator : (0:ℝ) < 2*(p:ℝ)^2*((p:ℝ)-1)^2 :=
      mul_pos (mul_pos (by norm_num) (pow_pos pos _)) (pow_pos prev _)
    rw [diff,div_le_div_iff₀ (pow_pos pos _) denominator]
    have enough : (0:ℝ) ≤ 3*(p:ℝ)-2 := by linarith only [pp]
    nlinarith only [mul_nonneg (sq_nonneg (p:ℝ)) enough]
  calc
    _ ≤ ∑ p ∈ Ico z K, 1/(p:ℝ)^3 :=
      sum_le_sum_of_subset_of_nonneg incl (fun _ _ _ => by positivity)
    _ ≤ ∑ p ∈ Ico z K, (f p-f (p+1)) := sum_le_sum fun p hp => step p (mem_Ico.mp hp).1
    _ = f z-f K := by
      have telescopes := sum_Ico_sub (fun p => -f p) (le_max_left z (S.sup id+1))
      simpa only [neg_sub_neg] using telescopes
    _ ≤ _ := sub_le_self _ (by dsimp [f]; positivity)

/-- A single bound on the two cofactor lists works for all translates of
the half-tent. The row arithmetic only supplies the counts and the weights. -/
theorem net_le_repeated_budget_sub_p2_mass {n a T₂ T₃ z : ℕ} {V Y L C₂ C₃ sq : ℝ}
    (hn : 2 ≤ n) (hz : 2 ≤ z) (hy : V ≤ Y) (yNonneg : 0 ≤ Y) (start : V < score z)
    (height : score (n^2+2*n:ℕ) ≤ 2*Y+V)
    (inside : ∀ m ∈ halfSupport n a z, n^2 < m ∧ m < (n+1)^2)
    (cube : n^2+2*n < (T₂+1)^3) (fourth : n^2+2*n < (T₃+1)^4)
    (lowerScore : ∀ p : ℕ, p.Prime → T₂ < p → L ≤ score p)
    (smallPairs : ((smallPrimes z T₂).card:ℝ) ≤ C₂)
    (smallCubes : ((smallPrimes z T₃).card:ℝ) ≤ C₃)
    (cofactors : Finset ℕ) (allowed : ∀ m ∈ halfSupport n a z,
      ∀ q : ℕ, 0 < q → q ≤ T₃ → q ∣ m → q ∈ cofactors) (largeCubes : (cofactors.card:ℝ) ≤ C₃)
    (square : squareSum z (2*Y+V) Y T₂ ≤ sq) :
    let H := (2*halfRadius n:ℕ)
    netMass n a z (2*Y+V) Y - (Y-V)*p2TentMass n a z ≤
      2*H*sq + ((Y-V)+2*max 0 (Y-L))*C₂ +
      (Y-V)*H/((z:ℝ)-1)^2 + 4*(Y-V)*C₃ := by
  intro H
  let S := halfSupport n a z
  have zPos : (0:ℝ) < z := by exact_mod_cast (show 0 < z by omega)
  have rebateNonneg : 0 ≤ Y-V := sub_nonneg.mpr hy
  have repeatCount : ((largeRepeatedPairs S T₂).card:ℝ) ≤ C₂ := by
    apply le_trans _ smallPairs
    exact_mod_cast large_repeated_pair_count S cube inside
      (fun _ mem q prime div => (mem_halfSupport.mp mem).2 q prime div)
  have cubeCount : ((largePrimeCubes S T₃).card:ℝ) ≤ C₃ :=
    (show ((largePrimeCubes S T₃).card:ℝ) ≤ cofactors.card by
      exact_mod_cast large_cube_count S cofactors fourth inside allowed).trans largeCubes
  have cubeBulk := reciprocal_cube_tail (smallPrimes z T₃) hz (by
    intro p hp
    exact_mod_cast (mem_filter.mp hp).2.2)
  apply (net_le_repeated_charges_sub_p2_mass hn zPos hy yNonneg start height inside lowerScore).trans
  have sqMain := mul_le_mul_of_nonneg_left square (show (0:ℝ) ≤ 2*H by positivity)
  have sqSmall := mul_le_mul_of_nonneg_left smallPairs rebateNonneg
  have sqLarge := mul_le_mul_of_nonneg_left repeatCount (show (0:ℝ) ≤ 2*max 0 (Y-L) by positivity)
  have cbSmall := mul_le_mul_of_nonneg_left cubeBulk
    (show (0:ℝ) ≤ 2*(Y-V)*H from mul_nonneg (mul_nonneg (by norm_num) rebateNonneg) (Nat.cast_nonneg _))
  have cbLarge := mul_le_mul_of_nonneg_left (add_le_add smallCubes cubeCount)
    (show (0:ℝ) ≤ 2*(Y-V) from mul_nonneg (by norm_num) rebateNonneg)
  rw [show 2*(Y-V)*(H:ℝ)*(1/(2*((z:ℝ)-1)^2)) = (Y-V)*H/((z:ℝ)-1)^2 by
    have nonzero : (z:ℝ)-1 ≠ 0 := by
      have : (2:ℝ) ≤ z := by exact_mod_cast hz
      linarith
    field_simp [nonzero]] at cbSmall
  exact (add_le_add (add_le_add (add_le_add (add_le_add sqMain sqSmall) sqLarge) cbSmall) cbLarge).trans_eq
    (by ring)

#print axioms cube_free_nonsquare_repeated_prime
#print axioms repeated_prime_pair
#print axioms large_repeated_pair_count
#print axioms large_cube_count
#print axioms net_le_repeated_charges_sub_p2_mass
#print axioms reciprocal_cube_tail
#print axioms net_le_repeated_budget_sub_p2_mass

end

end OppermannP2.HalfJoint
