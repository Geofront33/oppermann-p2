import CompleteSincRectangle
import CompleteSincBoxPrices
import SincPhysicalDiagonal
import ShiftedIdentityTensor

/-! The complete box estimate as a bounded physical tensor. This is the
interface consumed by the comparison masks of the identity fold. -/

namespace OppermannP2.CompleteSincCorrelation

open Finset Real LegendreP2 LegendreP2.Comparison TentTailCount
open SincPhysicalDiagonal (Inputs shortCutoff aspect moment moment_ratio)
open SincFourthGcdBudget (gcdMoment gcd_moment_physical)
open CompleteSincBoxPrices (normalizedPositive normalizedInverse bandwidth normalized_prices)
open private sqrt_add_le from CompleteSincWindow

noncomputable section

def diagonalFactor (M N : ℕ) (r : ℝ) : ℝ :=
  let Q := aspect M N r
  0.161*(6.27/(4*sqrt 2))*sqrt ((M:ℝ)/r)*
    sqrt (3.8+0.481*min (log N) (log (1+5*Q)+0.4))*sqrt (min 1 ((2.2*Q)^3))

def tensorPrice (M N : ℕ) (X r E rho : ℝ) : ℝ :=
  r*(sqrt ((M:ℝ)*E)*(diagonalFactor M N r+160*rho*(M:ℝ)^(1/2:ℝ)*N/X^(3/8:ℝ)+
      140*((M:ℝ)*N)^(5/4:ℝ)/X^(3/4:ℝ)) + 256*(M:ℝ)^2*(N:ℝ)^3/(π^2*r*X))

def tensorPriceFromDiagonal (M N : ℕ) (X r E rho diagonal : ℝ) : ℝ :=
  r*(sqrt ((M:ℝ)*E)*(diagonal+160*rho*(M:ℝ)^(1/2:ℝ)*N/X^(3/8:ℝ)+
      140*((M:ℝ)*N)^(5/4:ℝ)/X^(3/4:ℝ)) + 256*(M:ℝ)^2*(N:ℝ)^3/(π^2*r*X))

theorem normalized_diagonal {M : ℕ} {r E C : ℝ} (r0 : 0 ≤ r) (E0 : 0 ≤ E) :
    sqrt (E*((M:ℝ)^2/r*C))/2 = sqrt ((M:ℝ)*E)*(sqrt ((M:ℝ)/r)*sqrt C/2) := by
  have identity : E*((M:ℝ)^2/r*C) = (((M:ℝ)*E)*((M:ℝ)/r))*C := by ring
  rw [identity,sqrt_mul (by positivity : 0 ≤ ((M:ℝ)*E)*((M:ℝ)/r)),sqrt_mul (by positivity : 0 ≤ (M:ℝ)*E)]
  ring

private theorem old_moment_bounds {P T : ℕ} {r : ℝ} {S : Finset ℕ}
    (geom : Inputs (2*P) (2*T) r) (short : ∀ d ∈ S, 2*T ≤ d ∧ d < 4*T ∧ Odd d) :
    let M := 2*P
    let N := 2*T
    let Q := aspect M N r
    let C := moment N Q
    0 ≤ C ∧ gcdMoment S (shortCutoff M r) ≤ C ∧
      sqrt ((M:ℝ)/r)*sqrt C/2 ≤ diagonalFactor M N r := by
  intro M N Q C
  have size : 2 ≤ N := by have := geom.short_size; omega
  have ln : 0 ≤ log (N:ℝ) := log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have qp : 0 < Q := geom.aspect_pos
  have core : 0 ≤ min (log (N:ℝ)) (max 0 (log Q)) := le_min ln (le_max_left _ _)
  refine ⟨le_min (by positivity) (by linarith only [core]),?_,?_⟩
  · exact gcd_moment_physical S size (even_two_mul T) geom.cutoff_large qp geom.cutoff_scale
      (fun d hd => by obtain ⟨lo,hi,odd⟩ := short d hd; exact ⟨lo,by dsimp [N]; omega,odd⟩)
  · have val := mul_le_mul_of_nonneg_left (moment_ratio geom) (by positivity : 0 ≤ sqrt ((M:ℝ)/r))
    refine le_trans (le_of_eq (by ring)) (val.trans_eq ?_)
    dsimp only [M,N,Q,C,diagonalFactor]
    ring

private theorem tail_price_bound {P T K : ℕ} {r X : ℝ} (rp : 0 < r) (xp : 0 < X)
    (round : X/(32*r*((2*T:ℕ):ℝ)) ≤ (K:ℝ)) (tp : 0 < T)
    (I S : Finset ℕ) (long : I ⊆ Ico P (2*P)) (short : ∀ d ∈ S, 2*T ≤ d ∧ d < 4*T) :
    tailPrice I S r K ≤ 256*((2*P:ℕ):ℝ)^2*((2*T:ℕ):ℝ)^3/(π^2*r*X) := by
  let M : ℝ := 2*(P:ℝ)
  let N : ℝ := 2*(T:ℝ)
  have np : (0:ℝ) < N := by unfold N; positivity
  have lo : (∑ j ∈ I, oddCoordinate j) ≤ M^2 := by
    have geo := SincFourthDiagonal.odd_column_sum P
    calc
      _ ≤ ∑ j ∈ Ico P (2*P), oddCoordinate j := sum_le_sum_of_subset_of_nonneg long
        (fun _ _ _ => by unfold oddCoordinate; positivity)
      _ = 3*(P:ℝ)^2 := geo
      _ ≤ _ := by unfold M; nlinarith only [sq_nonneg (P:ℝ)]
  have shortCover : S ⊆ Ico (2*T) (4*T) := fun d hd => mem_Ico.mpr ⟨(short d hd).1,(short d hd).2⟩
  have count : S.card ≤ 2*T := (card_le_card shortCover).trans (by rw [Nat.card_Ico]; omega)
  have sh : (∑ d ∈ S, (d:ℝ)) ≤ 2*N^2 := by
    calc
      _ ≤ ∑ d ∈ S, 2*N := sum_le_sum fun d hd => by
        unfold N
        have u : (d:ℝ) ≤ 4*(T:ℝ) := by exact_mod_cast (short d hd).2.le
        linarith only [u]
      _ = (S.card:ℝ)*(2*N) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ N*(2*N) := mul_le_mul_of_nonneg_right (by unfold N; exact_mod_cast count) (by positivity)
      _ = _ := by ring
  have bound : X/(32*r*N) ≤ (K:ℝ) := by simpa only [N,Nat.cast_mul,Nat.cast_ofNat] using round
  have lower : 0 < X/(32*r*N) := by positivity
  unfold tailPrice
  calc
    _ ≤ 4*M^2*(2*N^2)/(π^2*r^2*(K:ℝ)) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul (mul_le_mul_of_nonneg_left lo (by norm_num)) sh (sum_nonneg fun _ _ => by positivity) (by positivity)
    _ ≤ 4*M^2*(2*N^2)/(π^2*r^2*(X/(32*r*N))) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left bound (by positivity))
    _ = 256*M^2*N^3/(π^2*r*X) := by field_simp; ring
    _ = _ := by simp only [M,N,Nat.cast_mul,Nat.cast_ofNat]

/-- Uniform weighted odd rectangle on the physical axes. The energy is
of the actual long multiplier, and no box-density estimate for that
axis is hidden in the Fourier kernel. -/
theorem indexed_tensor_bound_from_moment {len A P T : ℕ} {X E rho C d : ℝ}
    (I S : Finset ℕ) (a b : ℕ → ℂ) (stop : ℕ → ℕ)
    (wide : 2 ≤ len) (pp : 0 < P) (tp : 0 < T) (xp : 0 < X) (rho0 : 0 ≤ rho) (rho1 : rho ≤ 1)
    (long : I ⊆ Ico P (2*P)) (short : ∀ d ∈ S, 2*T ≤ d ∧ d < 4*T ∧ Odd d)
    (fits : ∀ j ∈ I, ∀ d ∈ S, (2*j+1)*d ≤ A)
    (energy : (∑ j ∈ I, ‖a j/(oddCoordinate j:ℂ)‖^2) ≤ E)
    (aw : ∀ j ∈ I, ‖a j‖ ≤ 1) (bw : ∀ d ∈ S, ‖b d‖ ≤ 1)
    (harmonic : (∑ d ∈ S, 1/(d:ℝ)) ≤ rho)
    (geom : Inputs (2*P) (2*T) (halfRadius len:ℝ))
    (moment0 : 0 ≤ C) (momentBound : gcdMoment S (shortCutoff (2*P) (halfRadius len:ℝ)) ≤ C)
    (diagBound : sqrt (((2*P:ℕ):ℝ)/(halfRadius len:ℝ))*sqrt C/2 ≤ d)
    (rad : 0.4949*sqrt X ≤ (halfRadius len:ℝ))
    (space : 2 ≤ X/(16*(halfRadius len:ℝ)*((2*T:ℕ):ℝ)))
    (rx : (halfRadius len:ℝ) ≤ X)
    (tl : X/4 ≤ ((A:ℝ)+halfRadius len)/2) (tu : ((A:ℝ)+halfRadius len)/2 ≤ X/2) :
    ‖gatedDiscrepancy len A I S a b stop‖ ≤ tensorPriceFromDiagonal (2*P) (2*T) X (halfRadius len) E rho d := by
  let r : ℝ := halfRadius len
  let M := 2*P
  let N := 2*T
  let L := shortCutoff M r
  let K := ⌊X/(16*r*(N:ℝ))⌋₊
  have np : 0 < N := by unfold N; omega
  have rp : 0 < r := geom.radius_pos
  obtain ⟨kp,round,hcap⟩ := floor_cutoff_bounds rp (Nat.cast_pos.mpr np) space
  have lp : 0 < L := (by norm_num : (0:ℝ) < 512).trans_le geom.cutoff_large
  have raw := rectangle_bound_of_moment I S a b stop wide kp pp tp xp rho0 lp moment0 momentBound
    long short fits energy aw bw harmonic (geom.odd_cutoff_cube rfl) rx tl tu hcap
  have E0 : 0 ≤ E := (sum_nonneg fun _ _ => sq_nonneg _).trans energy
  have diag : sqrt (E*((2*(P:ℝ))^2/r*C))/2 ≤ sqrt ((M:ℝ)*E)*d := by
    simpa only [M,Nat.cast_mul,Nat.cast_ofNat] using
      ((normalized_diagonal (M:=M) rp.le E0).trans_le
        (mul_le_mul_of_nonneg_left diagBound (sqrt_nonneg _)))
  let U := bandwidth M N r
  have u0 : 0 ≤ U := by unfold U bandwidth; positivity
  have ⟨pos,inv⟩ := normalized_prices geom.long_pos np xp E0 rho0 rho1 (by positivity : 0 ≤ 4*U)
    (by positivity : 0 ≤ 6*(U*sqrt U)) rad (show 4*U ≤ 4*bandwidth M N r from le_rfl)
    (show 6*(U*sqrt U) ≤ 6*(bandwidth M N r*sqrt (bandwidth M N r)) from le_rfl)
  have Ueq : cutoff P (2*T) r = U := by unfold cutoff U bandwidth M N; push_cast; ring
  have normalized : sqrt (E*offSquare P T X r rho)/2 ≤
      normalizedPositive M N X E rho (4*U) (6*(U*sqrt U))+normalizedInverse M N X E rho (4*U) := by
    unfold offSquare normalizedPositive normalizedInverse
    simp only [Ueq,M,N,Nat.cast_mul,Nat.cast_ofNat]
    rw [mul_add,←add_div]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply sqrt_add_le
    · positivity
    · unfold DeterminantCorrelation.inverseCost
      positivity
  have tail := tail_price_bound rp xp round tp I S long (fun d hd => ⟨(short d hd).1,(short d hd).2.1⟩)
  dsimp only at raw
  have rates := add_le_add (add_le_add diag (normalized.trans (add_le_add pos inv))) tail
  refine raw.trans (mul_le_mul_of_nonneg_left rates rp.le) |>.trans_eq ?_
  simp only [tensorPriceFromDiagonal,r,N]
  ring

theorem indexed_tensor_bound {len A P T : ℕ} {X E rho : ℝ}
    (I S : Finset ℕ) (a b : ℕ → ℂ) (stop : ℕ → ℕ)
    (wide : 2 ≤ len) (pp : 0 < P) (tp : 0 < T) (xp : 0 < X) (rho0 : 0 ≤ rho) (rho1 : rho ≤ 1)
    (long : I ⊆ Ico P (2*P)) (short : ∀ d ∈ S, 2*T ≤ d ∧ d < 4*T ∧ Odd d)
    (fits : ∀ j ∈ I, ∀ d ∈ S, (2*j+1)*d ≤ A)
    (energy : (∑ j ∈ I, ‖a j/(oddCoordinate j:ℂ)‖^2) ≤ E)
    (aw : ∀ j ∈ I, ‖a j‖ ≤ 1) (bw : ∀ d ∈ S, ‖b d‖ ≤ 1)
    (harmonic : (∑ d ∈ S, 1/(d:ℝ)) ≤ rho)
    (geom : Inputs (2*P) (2*T) (halfRadius len:ℝ))
    (rad : 0.4949*sqrt X ≤ (halfRadius len:ℝ))
    (space : 2 ≤ X/(16*(halfRadius len:ℝ)*((2*T:ℕ):ℝ)))
    (rx : (halfRadius len:ℝ) ≤ X)
    (tl : X/4 ≤ ((A:ℝ)+halfRadius len)/2) (tu : ((A:ℝ)+halfRadius len)/2 ≤ X/2) :
    ‖gatedDiscrepancy len A I S a b stop‖ ≤ tensorPrice (2*P) (2*T) X (halfRadius len) E rho := by
  obtain ⟨C0,hC,diag⟩ := old_moment_bounds geom short
  exact indexed_tensor_bound_from_moment I S a b stop wide pp tp xp rho0 rho1 long short fits
    energy aw bw harmonic geom C0 hC diag rad space rx tl tu

#print axioms indexed_tensor_bound

/-- Reindex the physical odd long support once to expose the complete
box price to the existing comparison-mask theorem. -/
theorem bounded_tensor_from_moment {n A B P T : ℕ} {E rho C d : ℝ}
    (I S : Finset ℕ) (β : ℕ → ℂ)
    (hn : 2 ≤ n) (ha : n^2 ≤ A) (hab : A ≤ B) (hb : B ≤ n^2+2*n) (wide : 2 ≤ B-A)
    (height : 8 ≤ logReference n) (pp : 0 < P) (tp : 0 < T) (rho0 : 0 ≤ rho) (rho1 : rho ≤ 1)
    (long : I ⊆ Ico (2*P) (4*P)) (odd : ∀ m ∈ I, Odd m)
    (short : ∀ d ∈ S, 2*T ≤ d ∧ d < 4*T ∧ Odd d)
    (degree : log ((2*P:ℕ):ℝ)+log ((2*T:ℕ):ℝ) ≤ (11/20:ℝ)*logReference n)
    (energy : (∑ m ∈ I, ‖β m/(m:ℂ)‖^2) ≤ E) (weight : ∀ m ∈ I, ‖β m‖ ≤ 1)
    (harmonic : (∑ d ∈ S, 1/(d:ℝ)) ≤ rho)
    (geom : Inputs (2*P) (2*T) (halfRadius (B-A):ℝ))
    (moment0 : 0 ≤ C) (momentBound : gcdMoment S (shortCutoff (2*P) (halfRadius (B-A):ℝ)) ≤ C)
    (diagBound : sqrt (((2*P:ℕ):ℝ)/(halfRadius (B-A):ℝ))*sqrt C/2 ≤ d)
    (rad : 0.4949*sqrt (reference n) ≤ (halfRadius (B-A):ℝ))
    (space : 2 ≤ reference n/(16*(halfRadius (B-A):ℝ)*((2*T:ℕ):ℝ))) :
    Bounded S I (fun d m => β m * (ScoreSieveOddTent.discrepancy (B-A) A (d*m):ℂ))
      (tensorPriceFromDiagonal (2*P) (2*T) (reference n) (halfRadius (B-A)) E rho d) := by
  let X := reference n
  let r : ℝ := halfRadius (B-A)
  let emb : ℕ ↪ ℕ := ⟨fun j => 2*j+1,by intro i j h; change 2*i+1=2*j+1 at h; omega⟩
  let J := (Ico P (2*P)).filter (fun j => emb j ∈ I)
  have covered : J.map emb = I := by
    ext m
    constructor
    · intro hm
      obtain ⟨j,hj,rfl⟩ := mem_map.mp hm
      exact (mem_filter.mp hj).2
    · intro hm
      obtain ⟨j,rfl⟩ := odd m hm
      have box := mem_Ico.mp (long hm)
      exact mem_map.mpr ⟨j,mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,hm⟩,rfl⟩
  have cast_odd (j : ℕ) : (emb j:ℂ) = (oddCoordinate j:ℂ) := by
    change ((2*j+1:ℕ):ℂ) = (oddCoordinate j:ℂ)
    simp [oddCoordinate]
  have xp : 0 < X := by unfold X; positivity
  obtain ⟨low,up⟩ := PrefixRectangle.actual_window_scale (fold:=1) hn ha hab hb (by decide)
  have tlo : X/4 ≤ ((A:ℝ)+r)/2 := by
    have low' : (X/2)/2 ≤ (A:ℝ)/2 := by simpa only [X,mul_one,Nat.cast_ofNat] using low
    linarith only [low',show 0 ≤ r from Nat.cast_nonneg _]
  have tu' : ((A:ℝ)+2*r)/2 ≤ X/2 := by simpa only [X,r,mul_one,Nat.cast_ofNat] using up
  have tHi : ((A:ℝ)+r)/2 ≤ X/2 := by linarith only [tu',show 0 ≤ r from Nat.cast_nonneg _]
  have rX : r ≤ X := by linarith only [tu',show (0:ℝ) ≤ A from Nat.cast_nonneg _,xp]
  have low' : (X/2)/2 ≤ (A:ℝ)/2 := by simpa only [X,mul_one,Nat.cast_ofNat] using low
  have center : X/2 ≤ (A:ℝ) := by linarith only [low']
  have area := ShiftedIdentityTensor.moduli_below_center xp height (M:=2*P) (N:=2*T)
    (by positivity) (by positivity) degree center
  have fits (j : ℕ) (hj : j ∈ J) (d : ℕ) (hd : d ∈ S) : (2*j+1)*d ≤ A := by
    have mt := (mem_Ico.mp (long (mem_filter.mp hj).2)).2
    have dt := (short d hd).2.1
    refine (Nat.mul_le_mul mt.le dt.le).trans ?_
    calc
      4*P*(4*T) = 4*(2*P)*(2*T) := by ring
      _ ≤ A := area
  intro sa la saNorm laNorm
  let a (j : ℕ) := la (emb j)*β (emb j)
  have aw (j : ℕ) (hj : j ∈ J) : ‖a j‖ ≤ 1 := by
    have inside := (mem_filter.mp hj).2
    unfold a
    rw [norm_mul]
    exact (mul_le_mul (laNorm _ inside) (weight _ inside) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have actualEnergy : (∑ j ∈ J, ‖a j/(oddCoordinate j:ℂ)‖^2) ≤ E := by
    calc
      _ ≤ ∑ j ∈ J, ‖β (emb j)/(emb j:ℂ)‖^2 := by
        apply sum_le_sum
        intro j hj
        unfold a
        rw [mul_div_assoc,←cast_odd,norm_mul]
        exact pow_le_pow_left₀ (by positivity)
          (mul_le_of_le_one_left (norm_nonneg _) (laNorm _ (mem_filter.mp hj).2)) 2
      _ = ∑ m ∈ I, ‖β m/(m:ℂ)‖^2 := by
        conv_rhs => rw [←covered,sum_map]
      _ ≤ E := energy
  have raw := indexed_tensor_bound_from_moment J S a sa (fun _ => 2*P) wide pp tp xp rho0 rho1
    (filter_subset _ _) short fits actualEnergy aw saNorm harmonic geom moment0 momentBound diagBound
    rad space rX tlo tHi
  have exactSum : gatedDiscrepancy (B-A) A J S a sa (fun _ => 2*P) =
      ∑ d ∈ S, ∑ m ∈ I, sa d*la m*(β m*(ScoreSieveOddTent.discrepancy (B-A) A (d*m):ℂ)) := by
    unfold gatedDiscrepancy
    have gate (j : ℕ) (hj : j ∈ J) : j < 2*P := (mem_Ico.mp (mem_filter.mp hj).1).2
    calc
      _ = ∑ j ∈ J, ∑ d ∈ S, sa d*la (emb j)*
          (β (emb j)*(ScoreSieveOddTent.discrepancy (B-A) A (d*emb j):ℂ)) := by
        apply sum_congr rfl
        intro j hj
        apply sum_congr rfl
        intro d _
        rw [ite_eq_left (gate j hj)]
        unfold a
        rw [show 2*j+1 = emb j from rfl,mul_comm (emb j) d]
        ring
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro d _
        conv_rhs => rw [←covered,sum_map]
  rwa [exactSum] at raw

theorem bounded_tensor {n A B P T : ℕ} {E rho : ℝ} (I S : Finset ℕ) (β : ℕ → ℂ)
    (hn : 2 ≤ n) (ha : n^2 ≤ A) (hab : A ≤ B) (hb : B ≤ n^2+2*n) (wide : 2 ≤ B-A)
    (height : 8 ≤ logReference n) (pp : 0 < P) (tp : 0 < T) (rho0 : 0 ≤ rho) (rho1 : rho ≤ 1)
    (long : I ⊆ Ico (2*P) (4*P)) (odd : ∀ m ∈ I, Odd m)
    (short : ∀ d ∈ S, 2*T ≤ d ∧ d < 4*T ∧ Odd d)
    (degree : log ((2*P:ℕ):ℝ)+log ((2*T:ℕ):ℝ) ≤ (11/20:ℝ)*logReference n)
    (energy : (∑ m ∈ I, ‖β m/(m:ℂ)‖^2) ≤ E) (weight : ∀ m ∈ I, ‖β m‖ ≤ 1)
    (harmonic : (∑ d ∈ S, 1/(d:ℝ)) ≤ rho)
    (geom : Inputs (2*P) (2*T) (halfRadius (B-A):ℝ))
    (rad : 0.4949*sqrt (reference n) ≤ (halfRadius (B-A):ℝ))
    (space : 2 ≤ reference n/(16*(halfRadius (B-A):ℝ)*((2*T:ℕ):ℝ))) :
    Bounded S I (fun d m => β m * (ScoreSieveOddTent.discrepancy (B-A) A (d*m):ℂ))
      (tensorPrice (2*P) (2*T) (reference n) (halfRadius (B-A)) E rho) := by
  obtain ⟨C0,hC,diag⟩ := old_moment_bounds geom short
  exact bounded_tensor_from_moment I S β hn ha hab hb wide height pp tp rho0 rho1 long odd short
    degree energy weight harmonic geom C0 hC diag rad space

#print axioms bounded_tensor
#print axioms bounded_tensor_from_moment

end
end OppermannP2.CompleteSincCorrelation
