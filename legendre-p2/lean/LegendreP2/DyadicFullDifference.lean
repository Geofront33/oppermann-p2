module

public import LegendreP2.DyadicLagEnvelope

@[expose] public section

namespace LegendreP2.TruncatedDifference
open Finset Bilinear TentFourier Real
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 500000

/-- Expanding the square on the short axis keeps each actual unordered
pair once, with both orientations restored by its conjugate. -/
private theorem halves (B : Finset ℕ) (F : ℕ→ℕ→ℝ) (symm : ∀u v,F u v=F v u) :
    ∑u∈B,∑v∈B,F u v = ∑u∈B,F u u+2*∑u∈B,∑v∈B.filter (u<·),F u v := by
  classical
  let a:=fun u v=>if u=v then F u v else 0
  let g:=fun u v=>if u<v then F u v else 0
  have part (u v : ℕ) : F u v=a u v+g u v+g v u := by
    rcases lt_trichotomy u v with less|eq|greater
    · simp [a,g,less,less.ne,less.asymm]
    · simp [a,g,eq]
    · simp [a,g,greater,greater.ne',greater.asymm,symm u v]
  have diag (u : ℕ) (hu:u∈B) : ∑v∈B,a u v=F u u:=by simp [a,hu]
  calc
    _=∑u∈B,∑v∈B,(a u v+g u v+g v u):=sum_congr rfl (fun u _=>sum_congr rfl (fun v _=>part u v))
    _=(∑u∈B,F u u)+(∑u∈B,∑v∈B,g u v)+(∑v∈B,∑u∈B,g u v):=by simp_rw [sum_add_distrib];rw [sum_congr rfl diag]
    _=_:=by rw [sum_comm (f:=fun v u=>g u v)];simp only [g,sum_filter];ring

private def directCorr (T : ℕ) (t : ℝ) (b : ℕ→ℂ) (u v : ℕ) :=
  ∑m∈Ico T (2*T),(shortRow t b m u*conj (shortRow t b m v)).re

theorem full_pairs {T P : ℕ} (tp : 0<T) (pp : 0<P)
    (A B : Finset ℕ) (a b : ℕ→ℂ) (asub : A⊆Ico T (2*T)) (bsub : B⊆Ico P (2*P))
    (ab : ∀m∈A,‖a m‖≤1) (bb : ∀u∈B,‖b u‖≤1) (t : ℝ) :
    ‖∑m∈A,a m*∑u∈B,shortRow t b m u‖^2 ≤
      (A.card:ℝ)*(B.card*T+2*∑u∈B,∑v∈B.filter (u<·),‖innerSum T (t*(v-u:ℕ)/((u:ℝ)*v))‖) := by
  let F:=directCorr T t b
  let z:=fun m=>∑u∈B,shortRow t b m u
  have D : ‖∑m∈A,a m*z m‖^2 ≤ (∑m∈A,‖a m‖^2)*(∑m∈A,‖z m‖^2) := by
    have tri :=norm_sum_le A (fun m=>a m*z m)
    simp only [norm_mul] at tri
    exact (pow_le_pow_left₀ (norm_nonneg _) tri 2).trans (sum_mul_sq_le_sq_mul_sq ..)
  have size : (∑m∈A,‖a m‖^2)≤(A.card:ℝ) := by
    calc
      _≤∑m∈A,(1:ℝ):=sum_le_sum fun m h=>by nlinarith [ab m h,norm_nonneg (a m)]
      _=_:=by simp
  have L := sum_le_sum_of_subset_of_nonneg asub (fun m _ _=>sq_nonneg ‖z m‖)
  have exactSum : ∑m∈Ico T (2*T),‖z m‖^2=∑u∈B,∑v∈B,F u v := by
    dsimp only [z,F,directCorr]
    simp_rw [complex_sq_sum]
    rw [sum_comm];apply sum_congr rfl;intro u _;rw [sum_comm]
  have sym (u v : ℕ) : F u v=F v u := by
    apply sum_congr rfl;intro m _
    simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im];ring
  have D' := D.trans (mul_le_mul size L (sum_nonneg fun m _=>sq_nonneg _) (Nat.cast_nonneg _))
  rw [exactSum,halves B F sym] at D'
  apply D'.trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply add_le_add
  · calc
      _≤∑u∈B,(T:ℝ) := by
        apply sum_le_sum;intro u hu
        have up:=pp.trans_le (mem_Ico.mp (bsub hu)).1
        have v:=onPair (T:=T) (t:=t) (v:=0) tp b up (bb u hu) (by simpa using bb u hu)
        simpa [F,directCorr,innerSum,phase,two_mul] using v
      _=_:=by simp
  · apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine sum_le_sum (fun u hu=>sum_le_sum (fun v hv=>?_))
    obtain ⟨hv,lt⟩:=mem_filter.mp hv
    have up:=pp.trans_le (mem_Ico.mp (bsub hu)).1
    have lr : u+(v-u)=v:=by omega
    have act:=onPair (T:=T) (t:=t) (v:=v-u) tp b up (bb u hu) (by rw [lr];exact bb v hv)
    have rr : (u:ℝ)+(v-u:ℕ)=v := by exact_mod_cast lr
    rw [lr,rr] at act;exact act

/-- The density-sensitive fully expanded estimate for both possible choices
of the short axis. It uses the arithmetic support counts K and J. -/
theorem full_of_pairs {T P : ℕ} (tp : 0<T) (pp : 0<P)
    (A B : Finset ℕ) (a b : ℕ→ℂ) (asub : A⊆Ico T (2*T)) (bsub : B⊆Ico P (2*P))
    (ab : ∀m∈A,‖a m‖≤1) (bb : ∀u∈B,‖b u‖≤1) {k : ℤ} {x : ℝ} (nz : (k:ℝ)*x≠0)
    (high : (∑u∈B,∑v∈B.filter (u<·),sqrt (((v-u:ℕ):ℝ)/P))≤(B.card:ℝ)^2/2)
    (low : (∑u∈B,∑v∈B.filter (u<·),(sqrt ((v-u:ℕ):ℝ))⁻¹)≤(4/3:ℝ)*B.card*sqrt B.card) :
    let F:=modeSize T P ((k:ℝ)*x)
    ‖rectPhase A B a b k x‖^2≤(A.card:ℝ)*(B.card*T+4*sqrt F*B.card^2+
      ((512/9:ℝ)*T*sqrt P/sqrt F)*B.card*sqrt B.card) := by
  let t:=(k:ℝ)*x
  let F:=modeSize T P t
  let U:=4*sqrt F
  let D:=lowerFactor T P t
  have ppR : 0<(P:ℝ) := by exact_mod_cast pp
  have base:=full_pairs tp pp A B a b asub bsub ab bb t
  have ph : rectPhase A B a b k x=∑m∈A,a m*∑u∈B,shortRow t b m u := by
    unfold rectPhase;apply sum_congr rfl;intro m _
    rw [mul_sum];apply sum_congr rfl;intro u _
    simp only [shortRow,t,Nat.cast_mul,mul_assoc,mul_div_assoc]
  rw [←ph] at base
  have cost (u : ℕ) (hu : u∈B) (v : ℕ) (hv : v∈B.filter (u<·)) :
      ‖innerSum T (t*(v-u:ℕ)/((u:ℝ)*v))‖ ≤
        U*sqrt (((v-u:ℕ):ℝ)/P)+D*(sqrt ((v-u:ℕ):ℝ))⁻¹ := by
    obtain ⟨hv,lt⟩:=mem_filter.mp hv
    have lr : u+(v-u)=v:=by omega
    have rr : (u:ℝ)+(v-u:ℕ)=v := by exact_mod_cast lr
    have bound:=lag_cell (R:=P) tp pp pp (Nat.sub_pos_of_lt lt) (mem_Ico.mp (bsub hu)).1
      (by rw [lr];exact (mem_Ico.mp (bsub hv)).2.le) nz
    rw [rr] at bound
    simp only [upperFactor,div_self ppR.ne',sqrt_one,mul_one] at bound
    norm_num1 at bound
    simpa only [U,D,F,t,div_eq_mul_inv] using bound
  have all_ := sum_le_sum fun u hu=>sum_le_sum (cost u hu)
  have up0 : 0≤U:=by dsimp only [U];positivity
  have dn0 : 0≤D:=by dsimp only [D,lowerFactor];positivity
  simp only [sum_add_distrib,←mul_sum] at all_
  have aa:=all_.trans (add_le_add (mul_le_mul_of_nonneg_left high up0) (mul_le_mul_of_nonneg_left low dn0))
  dsimp only
  apply base.trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply (add_le_add (le_refl ((B.card:ℝ)*T)) (mul_le_mul_of_nonneg_left aa (by norm_num : (0:ℝ)≤2))).trans_eq
  dsimp only [U,D,lowerFactor,F,t];ring

end
end LegendreP2.TruncatedDifference
