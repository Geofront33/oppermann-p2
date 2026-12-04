module

public import LegendreP2.JointWindow
public import LegendreP2.SquareLoss

@[expose] public section

namespace LegendreP2.Joint
open Finset FiniteTriangle FiniteSieve Greaves Cutpoints
noncomputable section
open scoped Classical

/-- The refund attached to a repeated prime of known upper score. -/
def squareWeight (J Y v : ℝ) := max 0 (min (3*Y-J) (2*Y-J+v))

/-- The least prime factor pays its full mark. Consequently a specified
repeated prime bounds the residual debit even if another prime is smaller. -/
theorem refund_of_prime {m q : ℕ} {J Y : ℝ} (hq : q∈m.primeFactors)
    (rough : ∀p∈m.primeFactors,J-2*Y≤score p) :
    3*Y-J-marked J Y m≤squareWeight J Y (score q) := by
  let P:=m.primeFactors
  have nz : P.Nonempty := ⟨q,hq⟩
  let a:=P.min' nz
  have ha : a∈P := min'_mem P nz
  have smallest {p : ℕ} (hp : p∈P) : a≤p := min'_le P p hp
  have notPaid : ¬paidBefore P (fun p=>score p) (J-Y) a := by
    rintro ⟨_,_,r,hr,_,lt,_⟩
    exact lt.not_ge (smallest hr)
  have clear : P.filter (·<a)=∅ := filter_eq_empty_iff.mpr fun p hp=>(smallest hp).not_gt
  have paid : Y-score a≤mark P (fun p=>score p) J Y a := by
    rw [mark,if_neg notPaid,charge]
    by_cases below : score a<Y
    · rw [if_pos below,clear,prod_empty,mul_one]
    · rw [if_neg below];linarith
  have mono : score a≤score q := score_mono (by exact_mod_cast (Nat.prime_of_mem_primeFactors ha).pos)
    (by exact_mod_cast smallest hq)
  have nonneg (p : ℕ) (_ : p∈P) : 0≤mark P (fun p=>score p) J Y p := mark_nonneg rough p
  have sum : mark P (fun p=>score p) J Y a≤marked J Y m := single_le_sum nonneg ha
  have nn : 0≤marked J Y m := sum_nonneg nonneg
  exact (le_min (by linarith) (by linarith)).trans (le_max_right _ _)

private theorem tent (n m : ℕ) : 0≤g n m ∧ g n m≤2 := by
  rw [g_eq_manuscript]
  have v : 0≤2*|(m:ℝ)-center n|/H n := by unfold H; positivity
  constructor
  · positivity
  · have h:=max_le (by norm_num : (0:ℝ)≤1) (show 1-2*|(m:ℝ)-center n|/H n≤1 by linarith)
    linarith

/-- If a small prime square divides an integer in the square window, its
whole positive excess is bounded by this prime's own weighted refund. -/
theorem square_refund {m p n : ℕ} {J Y v : ℝ} (pp : p.Prime) (pm : 0<m) (dv : p^2∣m)
    (small : score p≤v) (rough : ∀q∈m.primeFactors,J-2*Y≤score q) :
    (3*Y-J)*g n m-g n m*marked J Y m≤2*squareWeight J Y v := by
  have hq : p∈m.primeFactors:=pp.mem_primeFactors ((dvd_pow_self p (by decide : 2≠0)).trans dv) pm.ne'
  have hr := refund_of_prime hq rough
  have up : squareWeight J Y (score p)≤squareWeight J Y v := max_le_max_left 0 (min_le_min_left _ (by linarith))
  have h₁:=mul_le_mul_of_nonneg_left (hr.trans up) (tent n m).1
  have h₂:=mul_le_mul_of_nonneg_right (tent n m).2 (le_max_left 0 (min (3*Y-J) (2*Y-J+v)))
  unfold squareWeight at h₁ ⊢
  linarith only [h₁,h₂]


/-- Sum the separately weighted repeated-prime losses before applying the
unweighted cube-root bound to the large square divisors. -/
theorem inSquare_of_weighted_refunds {n z t c : ℕ} {J Y : ℝ} (hn : 1≤n) (hz : 1≤z)
    (ht : 2≤t) (cube : n^2+2*n<(c+1)^3) (hy : 0≤Y) (lam : 0≤3*Y-J)
    (start : J-2*Y≤score z) (height : score (n^2+2*n:ℕ)≤J)
    (P : Finset ℕ) (v : ℕ→ℝ) (prime : ∀p∈P,p.Prime) (upper : ∀p∈P,score p≤v p)
    (covers : ∀p:ℕ,p.Prime→z≤p→p<t→p∈P)
    (net : 2*(3*Y-J)*(2*n/((t:ℝ)-1)+2*c) +
      ∑p∈P,(2*squareWeight J Y (v p))*(2*n/(p^2:ℕ)+1) <
      (3*Y-J)*(∑m∈Richert.rough n z,g n m)-∑m∈Richert.rough n z,g n m*marked J Y m) :
    InSquare n := by
  classical
  let S:=Richert.rough n z
  let large:=S.filter (fun m=>∃p:ℕ,t≤p ∧ p^2∣m)
  let cost:=fun p=>2*squareWeight J Y (v p)
  let minor:=fun m=>∑p∈P,if p^2∣m then cost p else 0
  let major:=fun m=>if m∈large then 2*(3*Y-J) else 0
  have inside {m : ℕ} (hm : m∈S) : n^2<m ∧ m<(n+1)^2 := mem_Ioo.mp (mem_filter.mp hm).1
  have rough {m p : ℕ} (hm : m∈S) (hp : p∈m.primeFactors) : J-2*Y≤score p :=
    start.trans (score_mono (by exact_mod_cast (by omega : 0<z)) ((mem_filter.mp hm).2 p hp))
  have cn (p : ℕ) : 0≤cost p := mul_nonneg (by norm_num) (le_max_left ..)
  have nn (m : ℕ) (p : ℕ) (_ : p∈P) : 0≤(if p^2∣m then cost p else 0) := by split <;> first | exact cn _ | rfl
  have bn (m : ℕ) : 0≤major m := by dsimp only [major];split <;> first | positivity | rfl
  have sn (m : ℕ) : 0≤minor m := sum_nonneg (nn m)
  apply inSquare_of_mass S (fun m=>(3*Y-J)*g n m-g n m*marked J Y m) (fun m=>major m+minor m)
    (fun _ h=>inside h) _ _ hn
  · intro m hm three
    have pm := Nat.zero_lt_of_lt (inside hm).1
    by_cases sf : Squarefree m
    · have up : m≤n^2+2*n := by nlinarith [(inside hm).2]
      have paid := squarefree_marks sf hy three ((score_mono (by exact_mod_cast pm) (by exact_mod_cast up)).trans height)
        (fun _ h=>rough hm h)
      have pos:=mul_le_mul_of_nonneg_left paid (tent n m).1
      linarith only [pos,bn m,sn m]
    · rw [Nat.squarefree_iff_prime_squarefree] at sf
      push Not at sf
      obtain ⟨p,pr,dv⟩:=sf
      have sq : p^2∣m := by simpa only [pow_two] using dv
      by_cases big : t≤p
      · have inc : m∈large := mem_filter.mpr ⟨hm,p,big,sq⟩
        have mk : 0≤marked J Y m := sum_nonneg (fun _ _=>mark_nonneg (fun _ h=>rough hm h) _)
        have g₁:=mul_nonneg (tent n m).1 mk
        have g₂:=mul_le_mul_of_nonneg_left (tent n m).2 lam
        dsimp only [major];rw [if_pos inc]
        linarith only [g₁,g₂,sn m]
      · have q:=pr.mem_primeFactors ((dvd_mul_right p p).trans dv) pm.ne'
        have inP:=covers p pr (by exact_mod_cast (mem_filter.mp hm).2 p q) (by omega)
        have one:=single_le_sum (s:=P) (f:=fun q=>if q^2∣m then cost q else 0) (nn m) inP
        rw [if_pos sq] at one
        exact (square_refund pr pm sq (upper p inP) (fun _ h=>rough hm h)).trans
          (one.trans (le_add_of_nonneg_left (bn m)))
  · have massBig := SquareLoss.square_divisors_card ht cube large
      (fun _ h=>inside (mem_filter.mp h).1) (fun _ h=>(mem_filter.mp h).2)
    have filterBig : S.filter (·∈large)=large := by ext m;simp [large,and_left_comm,and_assoc]
    have big : ∑m∈S,major m≤2*(3*Y-J)*(2*n/((t:ℝ)-1)+2*c) := by
      dsimp only [major];rw [←sum_filter,filterBig,sum_const,nsmul_eq_mul,mul_comm]
      exact mul_le_mul_of_nonneg_left massBig (mul_nonneg (by norm_num) lam)
    have little : ∑m∈S,minor m≤∑p∈P,cost p*(2*n/(p^2:ℕ)+1) := by
      dsimp only [minor];rw [sum_comm]
      apply sum_le_sum
      intro p hp
      rw [←sum_filter,sum_const,nsmul_eq_mul,mul_comm]
      exact mul_le_mul_of_nonneg_left (SquareLoss.multiples_bound (pow_pos (prime p hp).pos 2) S
        (fun m h=>⟨(inside h).1,by nlinarith [(inside h).2]⟩)) (cn p)
    rw [sum_add_distrib,sum_sub_distrib,←mul_sum]
    exact (add_le_add big little).trans_lt net

end
end LegendreP2.Joint
