module

public import LegendreP2.DyadicLagEnvelope
public import LegendreP2.DyadicSpacing

@[expose] public section

namespace LegendreP2.TruncatedDifference
open Bilinear TentFourier Finset Real
noncomputable section
set_option maxHeartbeats 600000

def modeBudget (T P R : ℕ) (t a b : ℝ) :=
  1/(R:ℝ) + 8*a*sqrt (modeSize T P t)/T*sqrt ((R:ℝ)/P)
    + (128/3:ℝ)*b/sqrt (modeSize T P t)*sqrt ((P:ℝ)/R)

private theorem swap_lags (T R : ℕ) (B : Finset ℕ) (t : ℝ) :
    ∑v∈Ico 1 R,(R-v:ℕ)*lag T B t v =
      ∑u∈B,∑v∈DyadicSpacing.gaps B u R,(R-v:ℕ)*‖innerSum T (t*v/((u:ℝ)*(u+v)))‖ := by
  unfold lag pairsAt DyadicSpacing.gaps
  simp only [sum_filter,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl;intro u _
  apply sum_congr rfl;intro v _
  split_ifs <;> simp

theorem lag_moments {T P R : ℕ} (tp : 0<T) (rp : 0<R) (small : R≤P) {B : Finset ℕ}
    (bsub : B⊆Ico P (2*P)) {t a b : ℝ} (nz : t≠0)
    (moments : ∀u∈B,(∑v∈DyadicSpacing.gaps B u R,DyadicSpacing.positive R v)≤R*a ∧
      (∑v∈DyadicSpacing.gaps B u R,DyadicSpacing.negative R v)≤sqrt R*b) :
    (∑v∈Ico 1 R,(R-v:ℕ)*lag T B t v) ≤
      (B.card:ℝ)*R*(upperFactor T P R t*(R*a)+lowerFactor T P t*(sqrt R*b)) := by
  have rr : 0<(R:ℝ):=by exact_mod_cast rp
  have U0 : 0≤upperFactor T P R t:=by unfold upperFactor;positivity
  have D0 : 0≤lowerFactor T P t:=by unfold lowerFactor;positivity
  rw [swap_lags]
  let U:=upperFactor T P R t
  let D:=lowerFactor T P t
  have each (u : ℕ) (ub : u∈B) :
      (∑v∈DyadicSpacing.gaps B u R,(R-v:ℕ)*‖innerSum T (t*v/((u:ℝ)*(u+v)))‖) ≤
      (R:ℝ)*(U*(R*a)+D*(sqrt R*b)) := by
    let S:=DyadicSpacing.gaps B u R
    calc
      _≤∑v∈S,(R:ℝ)*(U*DyadicSpacing.positive R v+D*DyadicSpacing.negative R v) := by
        apply sum_le_sum;intro v hv
        obtain ⟨range_,hit⟩:=mem_filter.mp hv
        obtain ⟨left,right⟩:=mem_Ico.mp range_
        have point:=lag_cell tp (rp.trans_le small) rp left (mem_Ico.mp (bsub ub)).1 (mem_Ico.mp (bsub hit)).2.le nz
        apply (mul_le_mul_of_nonneg_left point (Nat.cast_nonneg (R-v))).trans_eq
        rw [Nat.cast_sub right.le]
        unfold DyadicSpacing.positive DyadicSpacing.negative
        dsimp only [U,D]
        field_simp <;> ring
      _=(R:ℝ)*(U*(∑v∈S,DyadicSpacing.positive R v)+D*(∑v∈S,DyadicSpacing.negative R v)) := by simp only [sum_add_distrib,←mul_sum]
      _≤_:=mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left (moments u ub).1 U0) (mul_le_mul_of_nonneg_left (moments u ub).2 D0)) rr.le
  calc
    _≤∑u∈B,((R:ℝ)*(U*(R*a)+D*(sqrt R*b))) := sum_le_sum each
    _=_:=by simp only [sum_const,nsmul_eq_mul];ring

theorem phase_as_sum (A B : Finset ℕ) (a b : ℕ→ℂ) (k : ℤ) (x : ℝ) :
    rectPhase A B a b k x = ∑m∈A,a m*∑u∈B,shortRow ((k:ℝ)*x) b m u := by
  unfold rectPhase;apply sum_congr rfl;intro m _
  rw [mul_sum];apply sum_congr rfl;intro u _
  simp only [shortRow,Nat.cast_mul,mul_assoc,mul_div_assoc]

/-- A sparse dyadic rectangle, including the case in which either support
is empty.  The two moments can come from ordinary or prime local spacing. -/
theorem mode_of_moments {T P R : ℕ} (tp : 0<T) (rp : 0<R) (small : R≤P)
    (A B : Finset ℕ) (a b : ℕ→ℂ) (asub : A⊆Ico T (2*T)) (bsub : B⊆Ico P (2*P))
    (ab : ∀m∈A,‖a m‖≤1) (bb : ∀u∈B,‖b u‖≤1) {k : ℤ} {x α β : ℝ} (nz : (k:ℝ)*x≠0)
    (moments : ∀u∈B,(∑v∈DyadicSpacing.gaps B u R,DyadicSpacing.positive R v)≤R*α ∧
      (∑v∈DyadicSpacing.gaps B u R,DyadicSpacing.negative R v)≤sqrt R*β) :
    ‖rectPhase A B a b k x‖^2 ≤
    (1+(R:ℝ)/P)*A.card*B.card*P*T*modeBudget T P R ((k:ℝ)*x) α β := by
  let t:=(k:ℝ)*x
  have raw:=truncated tp rp small A B a b asub bsub ab bb t
  rw [←phase_as_sum] at raw
  have sum:=lag_moments tp rp small bsub nz moments
  have mm : 0≤(R:ℝ)*B.card*T+2*∑v∈Ico 1 R,(R-v:ℕ)*lag T B t v := by
    apply add_nonneg (by positivity);apply mul_nonneg (by norm_num)
    exact sum_nonneg fun v _=>mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun l _=>norm_nonneg _)
  have lg : ((P+R-1:ℕ):ℝ)≤(P:ℝ)+R:=by exact_mod_cast Nat.sub_le (P+R) 1
  have r : 0<(R:ℝ):=by exact_mod_cast rp
  have p : 0<(P:ℝ):=by exact_mod_cast rp.trans_le small
  have tt : 0<(T:ℝ):=by exact_mod_cast tp
  have Fp : 0<modeSize T P t:=by unfold modeSize; exact div_pos (abs_pos.mpr nz) (mul_pos tt p)
  have plus:=add_le_add (le_refl ((R:ℝ)*B.card*T)) (mul_le_mul_of_nonneg_left sum (by norm_num : (0:ℝ)≤2))
  have scaled := raw.trans (mul_le_mul (mul_le_mul_of_nonneg_left lg (Nat.cast_nonneg A.card)) plus mm (by positivity))
  apply (le_div_iff₀ (sq_pos_of_pos r)).mpr (by simpa only [mul_comm (‖rectPhase A B a b k x‖^2)] using scaled) |>.trans_eq
  change _=(1+(R:ℝ)/P)*A.card*B.card*P*T*modeBudget T P R t α β
  dsimp only [upperFactor,lowerFactor,modeBudget]
  rw [sqrt_div r.le,sqrt_div p.le]
  have root : (sqrt (R:ℝ))^2=R:=sq_sqrt r.le
  have fp:=sqrt_pos.mpr Fp
  have sp:=sqrt_pos.mpr p
  have sr:=sqrt_pos.mpr r
  generalize hs : sqrt (R:ℝ)=rs at root sr ⊢
  rw [←root]
  dsimp only [t] at fp ⊢
  field_simp <;> ring

theorem ordinary_mode {T P R : ℕ} (tp : 0<T) (rp : 0<R) (small : R≤P)
    (A B : Finset ℕ) (a b : ℕ→ℂ) (asub : A⊆Ico T (2*T)) (bsub : B⊆Ico P (2*P))
    (ab : ∀m∈A,‖a m‖≤1) (bb : ∀u∈B,‖b u‖≤1) {k : ℤ} {x : ℝ} (nz : (k:ℝ)*x≠0) :
    ‖rectPhase A B a b k x‖^2 ≤
    (1+(R:ℝ)/P)*A.card*B.card*P*T*modeBudget T P R ((k:ℝ)*x) (4/15) (4/3) :=
  mode_of_moments tp rp small A B a b asub bsub ab bb nz (fun u _=>DyadicSpacing.ordinary rp B u)

end
end LegendreP2.TruncatedDifference
