import OppermannP2.HalfTerminalQuadraticDoubleWheel
import OppermannP2.HalfTerminalQuadraticConclusion

namespace OppermannP2.DoubleWheel

open Finset
open HalfJoint (netMass p2TentMass)
open SievePointwise (halfSupport mem_halfSupport squarefree_isP2_of_length)
open HalfGreaves (peakWeight peak_nonneg peak_le_two)
open LegendreP2.Greaves (score score_mono)
open LegendreP2.Joint (marked mark_nonneg squareWeight refund_of_prime squarefree_marks)
open LegendreP2.PrimeSquareDensity (allowance allowance_nonneg smallPrimes largeSquares)
open scoped Classical

noncomputable section
set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 41000

theorem net_le_allowance_add_p2_mass {n a T : ℕ} {z J Y : ℝ} (hn : 2 ≤ n) (hz : 0 < z)
    (hy : 0 ≤ Y) (lam : 0 ≤ 3*Y-J)
    (start : J-2*Y ≤ score z) (height : score (n^2+2*n:ℕ) ≤ J)
    (inside : ∀ m ∈ halfSupport n a z, n^2 < m ∧ m < (n+1)^2) :
    netMass n a z J Y ≤
      (∑ m ∈ halfSupport n a z,
        allowance (halfSupport n a z) z T (fun p => 2*squareWeight J Y (score p)) (2*(3*Y-J)) m) +
        (3*Y-J)*p2TentMass n a z := by
  let S := halfSupport n a z
  let w := fun p : ℕ => 2*squareWeight J Y (score p)
  let M := 2*(3*Y-J)
  have hM : 0 ≤ M := mul_nonneg (by norm_num) lam
  have weightBounds (p : ℕ) : 0 ≤ w p ∧ w p ≤ M := by
    have up := max_le lam (min_le_left (3*Y-J) (2*Y-J+score p))
    have nn := le_max_left 0 (min (3*Y-J) (2*Y-J+score p))
    dsimp only [w, squareWeight, M]
    exact ⟨by linarith only [nn], by linarith only [up]⟩
  have rough (m : ℕ) (hm : m ∈ S) (p : ℕ) (hp : p ∈ m.primeFactors) : J-2*Y ≤ score p :=
    start.trans (score_mono hz ((mem_halfSupport.mp hm).2 p
      (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)))
  have withoutP2 (m : ℕ) (hm : m ∈ S) (absent : ¬ IsP2 m) :
      (3*Y-J)*peakWeight n a m - peakWeight n a m*marked J Y m ≤ allowance S z T w M m := by
    have pm := Nat.zero_lt_of_lt (inside m hm).1
    have g₀ := peak_nonneg n a m
    have g₂ := peak_le_two n a m
    have nn (q : ℕ) (_ : q ∈ smallPrimes z T) : 0 ≤ if q^2 ∣ m then w q else 0 :=
      ite_nonneg (weightBounds q).1 le_rfl
    by_cases sf : Squarefree m
    · have m1 : 1 < m := (Nat.one_le_pow 2 n (by omega)).trans_lt (inside m hm).1
      have three : 3 ≤ m.primeFactorsList.length := by
        by_contra! missing
        exact absent (squarefree_isP2_of_length m1 sf (by omega))
      have up : m ≤ n^2+2*n := by nlinarith [(inside m hm).2]
      have upper : (m:ℝ) ≤ ((n^2+2*n:ℕ):ℝ) := by exact_mod_cast up
      have sh := (score_mono (by exact_mod_cast pm) upper).trans height
      have debit := mul_le_mul_of_nonneg_left (squarefree_marks sf hy three sh (rough m hm)) g₀
      have ann := allowance_nonneg S z T w hM (fun p _ => (weightBounds p).1) m
      linarith only [debit, ann]
    · rw [Nat.squarefree_iff_prime_squarefree] at sf
      push Not at sf
      obtain ⟨p, pr, dv⟩ := sf
      have sq : p^2 ∣ m := by simpa only [pow_two] using dv
      by_cases big : T < p
      · have inc : m ∈ largeSquares S T := mem_filter.mpr ⟨hm, p, big, sq⟩
        have paid : 0 ≤ marked J Y m := sum_nonneg (fun _ _ => mark_nonneg (rough m hm) _)
        have left := mul_nonneg g₀ paid
        have right := mul_le_mul_of_nonneg_left g₂ lam
        have rest := sum_nonneg nn
        unfold allowance
        rw [ite_eq_left inc]
        dsimp only [M]
        linarith only [left, right, rest]
      · have pf := pr.mem_primeFactors ((dvd_mul_right p p).trans dv) pm.ne'
        have hp : p ∈ smallPrimes z T := mem_filter.mpr ⟨mem_Icc.mpr ⟨pr.pos, by omega⟩, pr,
          (mem_halfSupport.mp hm).2 p pr (Nat.dvd_of_mem_primeFactors pf)⟩
        have one := single_le_sum nn hp
        rw [ite_eq_left sq] at one
        have paid := mul_le_mul_of_nonneg_left (refund_of_prime pf (rough m hm)) g₀
        have loss : (3*Y-J)*peakWeight n a m - peakWeight n a m*marked J Y m ≤ w p := by
          calc
            _ = peakWeight n a m*(3*Y-J-marked J Y m) := by ring
            _ ≤ peakWeight n a m*squareWeight J Y (score p) := paid
            _ ≤ w p := mul_le_mul_of_nonneg_right g₂
              (le_max_left 0 (min (3*Y-J) (2*Y-J+score p)))
        unfold allowance
        exact loss.trans (one.trans (le_add_of_nonneg_left (ite_nonneg hM le_rfl)))
  have point (m : ℕ) (hm : m ∈ S) :
      (3*Y-J)*peakWeight n a m - peakWeight n a m*marked J Y m ≤
        allowance S z T w M m + if IsP2 m then (3*Y-J)*peakWeight n a m else 0 := by
    by_cases h : IsP2 m
    · rw [ite_eq_left h]
      have paid : 0 ≤ marked J Y m := sum_nonneg (fun _ _ => mark_nonneg (rough m hm) _)
      have loss := mul_nonneg (peak_nonneg n a m) paid
      have ann := allowance_nonneg S z T w hM (fun p _ => (weightBounds p).1) m
      linarith only [loss, ann]
    · simpa only [ite_eq_right h, add_zero] using withoutP2 m hm h
  have total := sum_le_sum point
  have p2_sum : (∑ m ∈ S, if IsP2 m then (3*Y-J)*peakWeight n a m else 0) =
      (3*Y-J)*p2TentMass n a z := by
    unfold p2TentMass
    rw [← sum_filter,mul_sum]
  rw [sum_sub_distrib, ← mul_sum, sum_add_distrib, p2_sum] at total
  exact total

theorem net_le_wheel_add_p2_mass {n a T : ℕ} {J Y : ℝ} (hn : 2≤n)
    (cube : n^2+2*n<(T+1)^3) (hy : 0≤Y) (lam : 0≤3*Y-J) (trim : J-2*Y=800)
    (start : J-2*Y ≤ score 5793) (height : score (n^2+2*n:ℕ) ≤ J)
    (inside : ∀ m ∈ halfSupport n a 5793,n^2 < m ∧ m<(n+1)^2) :
    netMass n a 5793 J Y ≤ 2*(2*halfRadius n:ℕ)*factor210+98*(3*Y-J)*T+(3*Y-J)*p2TentMass n a 5793 := by
  have net := net_le_allowance_add_p2_mass (T:=T) hn (by norm_num) hy lam start height inside
  have square := real_square_wheel trim lam cube (halfSupport n a 5793) inside
    (H:=2*halfRadius n) (fun m hm => ⟨(mem_halfSupport.mp hm).1.1,(mem_halfSupport.mp hm).1.2.le⟩)
    (fun m hm p prime dv => by exact_mod_cast (mem_halfSupport.mp hm).2 p prime dv)
  exact net.trans (add_le_add square le_rfl)

theorem net_le_wheel_add_p2_count {n a T : ℕ} {J Y : ℝ} (hn : 2≤n)
    (cube : n^2+2*n<(T+1)^3) (hy : 0≤Y) (lam : 0≤3*Y-J) (trim : J-2*Y=800)
    (start : J-2*Y ≤ score 5793) (height : score (n^2+2*n:ℕ) ≤ J)
    (inside : ∀ m ∈ halfSupport n a 5793,n^2 < m ∧ m<(n+1)^2) :
    netMass n a 5793 J Y ≤ 2*(2*halfRadius n:ℕ)*factor210+98*(3*Y-J)*T+
      2*(3*Y-J)*(((halfSupport n a 5793).filter IsP2).card:ℝ) := by
  have mass := net_le_wheel_add_p2_mass hn cube hy lam trim start height inside
  have count : p2TentMass n a 5793 ≤ 2*(((halfSupport n a 5793).filter IsP2).card:ℝ) := by
    unfold p2TentMass
    calc
      _ ≤ ∑ _∈(halfSupport n a 5793).filter IsP2,(2:ℝ) := sum_le_sum (fun m _ => peak_le_two n a m)
      _ = _ := by simp [sum_const,nsmul_eq_mul,mul_comm]
  have paid := mul_le_mul_of_nonneg_left count lam
  linarith only [mass,paid]

def wheelWord (hi : ℕ) : ℕ :=
  LegendreP2.Elementary.up (2^44*88807424) (9098382475*(hi-400))+1

theorem wheelWord_le {hi : ℕ} (pos : 0<hi-400) :
    (2:ℝ)^44*factor210/(hi-400:ℕ)+1 ≤ wheelWord hi := by
  have p : 0 < 9098382475*(hi-400) := Nat.mul_pos (by decide) pos
  have round := LegendreP2.FiniteTriangle.up_real (2^44*88807424) (9098382475*(hi-400)) p
  unfold wheelWord factor210
  push_cast at round ⊢
  norm_num [←mul_div_assoc,div_div] at round ⊢
  exact round

theorem p2_count_of_wheel_debits {n a T : ℕ} {J Y normal B D C reserve : ℝ}
    (hn : 2≤n) (cube : n^2+2*n<(T+1)^3)
    (hy : 0≤Y) (lam : 0≤3*Y-J) (trim : J-2*Y=800)
    (start : J-2*Y ≤ score 5793) (height : score (n^2+2*n:ℕ) ≤ J) (norm : 0≤normal)
    (inside : ∀ m ∈ halfSupport n a 5793,n^2 < m ∧ m<(n+1)^2)
    (base : B ≤ normal*((3*Y-J)*(∑ m ∈ halfSupport n a 5793,peakWeight n a m)))
    (marks : normal*(∑ m ∈ halfSupport n a 5793,peakWeight n a m*marked J Y m) ≤ D)
    (square : normal*(2*(2*halfRadius n:ℕ)*factor210+98*(3*Y-J)*T) ≤ C)
    (margin : D+C+reserve ≤ B) :
    reserve ≤ normal*(2*(3*Y-J)*(((halfSupport n a 5793).filter IsP2).card:ℝ)) := by
  have paid := mul_le_mul_of_nonneg_left
    (net_le_wheel_add_p2_count hn cube hy lam trim start height inside) norm
  unfold netMass at paid
  rw [mul_sub,mul_add normal] at paid
  linarith only [base,marks,square,margin,paid]

open LegendreP2
open private width_floor from OppermannP2.HalfGreavesDensity
open private base_readout from OppermannP2.HalfTerminalQuadraticConclusion
open HalfTerminalQuadratic (baseWord)
open HalfJoint (width grossWord)

theorem wheel_square_bound {n lo hi : ℕ}
    (large : 511≤n) (lower : 29504≤lo) (higher : lo≤hi) (upper : hi≤31296)
    (band : InFiniteScore lo hi n) :
    let T := (2:ℕ)^HalfGreaves.cubeExponent hi
    let H := 2*halfRadius n
    let Y := hi-400
    n^2+2*n<(T+1)^3 ∧
      (Grid.Q:ℝ)/H*(2*H*factor210+98*(3*(Y:ℝ)-(2*hi:ℕ))*T)/Y ≤ wheelWord hi := by
  intro T H Y
  have cube : n^2+2*n<(T+1)^3 :=
    (HalfGreaves.cube_bounds band).trans_lt (Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by decide))
  have len := width_floor large (by omega : 1≤lo) band
  have hH : (0:ℝ)<H := by exact_mod_cast (Nat.two_pow_pos ((lo-1)/128)).trans_le len
  have yPos : 0<hi-400 := by omega
  have hy : (0:ℝ)<Y := by exact_mod_cast yPos
  have order : T*2^50≤H := by
    have bound : HalfGreaves.cubeExponent hi≤163 := by
      unfold HalfGreaves.cubeExponent LegendreP2.Elementary.up
      omega
    unfold T
    rw [←pow_add]
    exact (Nat.pow_le_pow_right (by decide) (show HalfGreaves.cubeExponent hi+50 ≤ (lo-1)/128
      by omega)).trans len
  have small : (T:ℝ)/H ≤ 1/(2:ℝ)^50 := by
    apply (div_le_iff₀ hH).mpr
    rw [div_mul_eq_mul_div, one_mul]
    exact (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast order)
  have lam : 3*(Y:ℝ)-(2*hi:ℕ) ≤ Y := by
    have yMax : (Y:ℝ)≤hi := by exact_mod_cast Nat.sub_le hi 400
    push_cast
    linarith only [yMax]
  have price := normalized_wheel_charge hH hy lam (show (0:ℝ)≤T by positivity) small
  rw [show (Grid.Q:ℝ)=(2:ℝ)^43 by norm_num [Grid.Q]]
  exact ⟨cube,price.trans (wheelWord_le yPos)⟩

theorem count_of_terminal_mark_with_wheel {n lo hi cost reserve : ℕ}
    (lower : 29504 ≤ lo) (order : lo ≤ hi) (fit : lo ≤ 33536) (upper : hi≤31296)
    (row : InFiniteScore lo hi n)
    (debit : ∀ A, A=n^2 ∨ A=n*(n+1) →
      (Grid.Q:ℝ)/width n*(∑ m∈halfSupport n A 5793,peakWeight n A m*
        marked (2*hi:ℕ) (hi-400:ℕ) m)/(hi-400:ℕ) ≤ cost)
    (room : cost+(wheelWord hi)+reserve ≤ grossWord (baseWord lo) hi (hi-400))
    {A : ℕ} (side : A=n^2 ∨ A=n*(n+1)) :
    reserve*(2*halfRadius n) ≤ 2*Grid.Q*((halfSupport n A 5793).filter IsP2).card := by
  have large : (2:ℕ)^60 ≤ n := by
    by_contra! tooSmall
    have h := Nat.pow_le_pow_left (Nat.succ_le_of_lt tooSmall) 128
    rw [←pow_mul] at h
    exact (lt_irrefl _) ((Nat.pow_lt_pow_right (by decide) (show 60*128<lo by omega)).trans_le
      (row.1.trans h))
  have basic : 511≤n := (by decide : 511≤2^60).trans large
  let T := (2:ℕ)^HalfGreaves.cubeExponent hi
  let Y := hi-400
  let J := 2*hi
  let normal := (Grid.Q:ℝ)/width n/Y
  let base := grossWord (baseWord lo) hi Y
  have ypos : 0 < (Y:ℝ) := by exact_mod_cast (show 0<Y by dsimp [Y]; omega)
  have rebate : (J:ℝ)-2*Y=800 := by
    unfold J Y
    rw [Nat.cast_mul,Nat.cast_sub (by omega : 400≤hi)]
    push_cast
    ring
  have start : (J:ℝ)-2*Y ≤ score 5793 := by
    rw [rebate]
    have h := Greaves.score_mono (x:=(2:ℝ)^8) (by positivity) (by norm_num : (2:ℝ)^8≤5793)
    rw [HalfGreaves.score_pow_two] at h
    norm_num at h
    exact (show (800:ℝ)≤1024 by norm_num).trans h
  have nonneg : 0 ≤ 3*(Y:ℝ)-J := by
    have room : J ≤ 3*Y := by dsimp [J,Y]; omega
    exact sub_nonneg.mpr (by exact_mod_cast room)
  have height : score (n^2+2*n:ℕ) ≤ (J:ℝ) := by
    apply (HalfGreaves.score_le_iff_pow_le (by omega : 0<n^2+2*n)).mpr
    calc
      _ ≤ ((n+1)^2)^128 := Nat.pow_le_pow_left (by nlinarith) _
      _ = ((n+1)^128)^2 := by rw [←pow_mul,←pow_mul]
      _ ≤ ((2:ℕ)^hi)^2 := Nat.pow_le_pow_left row.2 _
      _ = 2^J := by unfold J; rw [←pow_mul,Nat.mul_comm hi]
  have squares := wheel_square_bound basic lower order upper row
  have realMargin : (cost:ℝ)+((wheelWord hi):ℝ)+reserve ≤ base := by exact_mod_cast room
  have inside (m : ℕ) (hm : m ∈ halfSupport n A 5793) : n^2 < m ∧ m < (n+1)^2 := by
    have live := (halfTent_pos_iff (by omega : 2 ≤ n)).mpr (SievePointwise.mem_halfSupport.mp hm).1
    rcases side with rfl | rfl
    · obtain ⟨left,right⟩ := lower_halfTent_support (by omega) live
      exact ⟨left,right.trans (nested_endpoints n).2⟩
    · obtain ⟨left,right⟩ := upper_halfTent_support (by omega) live
      exact ⟨lt_of_le_of_lt (nested_endpoints n).1 left,right⟩
  have baseBound : (base:ℝ) ≤ normal*((3*(Y:ℝ)-J)*
      (∑ m ∈ halfSupport n A 5793,peakWeight n A m)) := by
    have h := base_readout (A:=A) large fit row
    have whole : J≤3*Y := by dsimp [J,Y]; omega
    have rounding : (base:ℝ)*Y ≤ (baseWord lo:ℝ)*(3*Y-J) := by
      have h := Nat.div_mul_le_self (baseWord lo*(3*Y-J)) Y
      change (base:ℕ)*Y≤baseWord lo*(3*Y-J) at h
      have cast : (base:ℝ)*Y ≤ ((baseWord lo*(3*Y-J):ℕ):ℝ) := by exact_mod_cast h
      rw [Nat.cast_mul,Nat.cast_sub whole] at cast
      simpa only [Nat.cast_mul,Nat.cast_ofNat] using cast
    have physical := mul_le_mul_of_nonneg_right h (div_nonneg nonneg ypos.le)
    calc
      _ ≤ (baseWord lo:ℝ)*(3*Y-J)/Y := (le_div_iff₀ ypos).mpr rounding
      _ = (baseWord lo:ℝ)*((3*Y-J)/Y) := mul_div_assoc ..
      _ ≤ _ := physical
      _ = _ := by dsimp [normal]; ring
  have counted := p2_count_of_wheel_debits (T:=T) (normal:=normal)
    (B:=base) (D:=cost) (C:=(wheelWord hi)) (reserve:=(reserve:ℝ))
    (by omega) squares.1 ypos.le nonneg rebate start height
    (by unfold normal width; positivity) inside baseBound
    ((le_of_eq (by unfold normal J Y; ring)).trans (debit A side))
    ((le_of_eq (by unfold normal width J; ring)).trans squares.2) realMargin
  have widthPos : (0:ℝ) < width n := by
    exact_mod_cast (show 0 < 2*halfRadius n by unfold halfRadius; omega)
  let count := ((halfSupport n A 5793).filter IsP2).card
  have fraction : (3*(Y:ℝ)-J)/Y ≤ 1 := by
    apply (div_le_one ypos).mpr
    have : (2*Y:ℕ) ≤ J := by unfold J Y; omega
    have h : 2*(Y:ℝ) ≤ J := by exact_mod_cast this
    linarith
  have perWidth : (reserve:ℝ) ≤ 2*(Grid.Q:ℝ)*count/width n := by
    refine counted.trans ?_
    change normal*(2*(3*(Y:ℝ)-J)*count) ≤ _
    calc
      _ = (2*(Grid.Q:ℝ)*count/width n)*((3*(Y:ℝ)-J)/Y) := by unfold normal; ring
      _ ≤ (2*(Grid.Q:ℝ)*count/width n)*1 := mul_le_mul_of_nonneg_left fraction (by positivity)
      _ = _ := mul_one _
  exact_mod_cast (le_div_iff₀ widthPos).mp perWidth

theorem holdsAt_of_terminal_mark_with_wheel {n lo hi cost : ℕ}
    (lower : 29504 ≤ lo) (order : lo ≤ hi) (fit : lo ≤ 33536) (upper : hi≤31296)
    (row : InFiniteScore lo hi n)
    (debit : ∀ A, A=n^2 ∨ A=n*(n+1) →
      (Grid.Q:ℝ)/width n*(∑ m∈halfSupport n A 5793,peakWeight n A m*
        marked (2*hi:ℕ) (hi-400:ℕ) m)/(hi-400:ℕ) ≤ cost)
    (positive : cost+wheelWord hi<grossWord (baseWord lo) hi (hi-400)) : HoldsAt n := by
  have basic : 2 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (show n+1 ≤ 2 by omega) 128
    exact ((Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) (by omega : 128 < lo)).not_ge (row.1.trans cap))
  have support (A : ℕ) (side : A=n^2 ∨ A=n*(n+1)) :
      ∃ m ∈ halfSupport n A 5793, IsP2 m := by
    have count := count_of_terminal_mark_with_wheel lower order fit upper row debit
      (reserve:=1) (by omega) side
    have widthPos : 0 < 2*halfRadius n := by unfold halfRadius; omega
    have nonempty : ((halfSupport n A 5793).filter IsP2).Nonempty := by
      apply card_pos.mp
      by_contra! zero
      rw [Nat.eq_zero_of_le_zero zero, mul_zero, one_mul] at count
      omega
    obtain ⟨m, member⟩ := nonempty
    exact ⟨m,(mem_filter.mp member).1,(mem_filter.mp member).2⟩
  obtain ⟨p,hp,witnessLeft⟩ := support (n^2) (Or.inl rfl)
  obtain ⟨q,hq,witnessRight⟩ := support (n*(n+1)) (Or.inr rfl)
  have left := lower_halfTent_support basic ((halfTent_pos_iff basic).mpr (SievePointwise.mem_halfSupport.mp hp).1)
  have right := upper_halfTent_support basic ((halfTent_pos_iff basic).mpr (SievePointwise.mem_halfSupport.mp hq).1)
  exact ⟨⟨p,left.1,left.2,witnessLeft⟩,⟨q,right.1,right.2,witnessRight⟩⟩

#print axioms net_le_allowance_add_p2_mass
#print axioms net_le_wheel_add_p2_count
#print axioms wheelWord_le
#print axioms wheel_square_bound
#print axioms count_of_terminal_mark_with_wheel
#print axioms holdsAt_of_terminal_mark_with_wheel

end
end OppermannP2.DoubleWheel
