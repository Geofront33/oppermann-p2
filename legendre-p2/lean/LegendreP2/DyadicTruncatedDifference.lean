module

public import LegendreP2.Bilinear
public import LegendreP2.DyadicTentRectangle

@[expose] public section

namespace LegendreP2.TruncatedDifference
open Finset Bilinear TentFourier
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 500000
set_option maxRecDepth 3000

/-- Two short-axis support points at the specified positive displacement. -/
def pairsAt (B : Finset ℕ) (v : ℕ) := B.filter (fun l=>l+v∈B)
def lag (T : ℕ) (B : Finset ℕ) (t : ℝ) (v : ℕ) :=
  ∑ l∈pairsAt B v, ‖innerSum T (t*v/((l:ℝ)*(l+v)))‖

private def row (B : Finset ℕ) (b : ℕ→ℂ) (t : ℝ) (m u : ℕ) :=
  if u∈B then shortRow t b m u else 0

private def corr (T P R : ℕ) (B : Finset ℕ) (b : ℕ→ℂ) (t : ℝ) (r s : ℕ) :=
  ∑ l∈Ico (P+1-R) (2*P), ∑m∈Ico T (2*T),
    (extendShort P (row B b t) m (l+r)*conj (extendShort P (row B b t) m (l+s))).re

private theorem comm_corr (T P R : ℕ) (B : Finset ℕ) (b : ℕ→ℂ) (t : ℝ) (r s : ℕ) :
    corr T P R B b t r s=corr T P R B b t s r := by
  unfold corr
  apply sum_congr rfl;intro l _
  apply sum_congr rfl;intro m _
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

theorem onPair {T : ℕ} (tp : 0<T) {t : ℝ} (b : ℕ→ℂ) {l v : ℕ} (lp : 0<l)
    (bl : ‖b l‖≤1) (bv : ‖b (l+v)‖≤1) :
    (∑m∈Ico T (2*T),(shortRow t b m l*conj (shortRow t b m (l+v))).re) ≤
      ‖innerSum T (t*v/((l:ℝ)*(l+v)))‖ := by
  rw [←Complex.re_sum]
  have eqn : (∑m∈Ico T (2*T),shortRow t b m l*conj (shortRow t b m (l+v)))=
      (b l*conj (b (l+v)))*innerSum T (t*v/((l:ℝ)*(l+v))) := by
    unfold innerSum;rw [mul_sum];apply sum_congr rfl;intro m hm
    have mp : (m:ℝ)≠0:=by exact_mod_cast (tp.trans_le (mem_Ico.mp hm).1).ne'
    have ll : (l:ℝ)≠0:=by exact_mod_cast lp.ne'
    have vp : (l:ℝ)+v≠0:=by positivity
    simp only [shortRow,map_mul,Nat.cast_add]
    rw [←reciprocal_phase_difference mp ll vp]; ring
  rw [eqn]
  apply (Complex.re_le_norm _).trans
  rw [norm_mul,norm_mul,Complex.norm_conj]
  exact mul_le_of_le_one_left (norm_nonneg _) (mul_le_one₀ bl (norm_nonneg _) bv)

private theorem corr_lag {T P R : ℕ} (t : ℝ) {B : Finset ℕ} (b : ℕ→ℂ)
    (sub : B⊆Ico P (2*P)) (bt : ∀l∈B,‖b l‖≤1) (tp : 0<T) (rp : 0<R) (rl : R≤P)
    {r s : ℕ} (rs : r≤s) (sr : s<R) : corr T P R B b t r s≤lag T B t (s-r) := by
  let v:=s-r
  let D:=Ico (P+1-R+r) (2*P+r)
  let f:=fun l=>∑m∈Ico T (2*T),
    (extendShort P (row B b t) m l*conj (extendShort P (row B b t) m (l+v))).re
  have start : corr T P R B b t r s=∑l∈D,f l := by
    unfold corr
    have shift (l:ℕ) : l+s=(l+r)+v:=by dsimp [v];omega
    simp_rw [shift]
    change (∑l∈Ico (P+1-R) (2*P),f (l+r))=_
    rw [sum_Ico_add']
  have part : pairsAt B v⊆D := by
    intro l h
    obtain ⟨lo,hi⟩:=mem_Ico.mp (sub (mem_filter.mp h).1)
    apply mem_Ico.mpr;constructor <;> omega
  have clip (u m : ℕ) (no : u∉B) : extendShort P (row B b t) m u=0 := by
    simp [extendShort,row,no]
  have restricted : (∑l∈D,f l) =∑l∈pairsAt B v,f l := by
    symm;apply sum_subset part;intro l _ no
    apply sum_eq_zero; intro m _
    by_cases h : l∈B
    · have pass : l+v∉B:=fun h2=>no (mem_filter.mpr ⟨h,h2⟩)
      simp [clip _ _ pass]
    · simp [clip _ _ h]
  rw [start,restricted]
  apply sum_le_sum
  intro l hl
  obtain ⟨left,right⟩:=mem_filter.mp hl
  have pos:=rp.trans_le (rl.trans (mem_Ico.mp (sub left)).1)
  simpa only [f,extendShort,if_pos (sub left),if_pos (sub right),row,if_pos left,if_pos right]
    using onPair (v:=v) (t:=t) tp b pos (bt l left) (bt _ right)

private def distCost (H : ℕ→ℝ) (r s : ℕ) := if s<r then H (r-s) else H (s-r)

private theorem byGap (H : ℕ→ℝ) (R : ℕ) :
    (∑r∈range R,∑s∈range R,distCost H r s) =
      2*(∑v∈range R,(R-v:ℕ)*H v)-(R:ℝ)*H 0 := by
  induction R with
  | zero=>simp
  | succ R ih=>
    have cols : (∑r∈range R,distCost H r R)=∑v∈Ico 1 (R+1),H v := by
      rw [←Nat.Ico_zero_eq_range]
      calc
        _=∑r∈Ico 0 R,H (R-r):=sum_congr rfl (fun r hr=>if_neg (by have :=mem_Ico.mp hr;omega))
        _=_:=by rw [sum_Ico_reflect H 0 (by omega:R≤R+1)];simp
    have rows : (∑r∈range R,distCost H R r)=∑v∈Ico 1 (R+1),H v := by
      rw [←cols];apply sum_congr rfl;intro r hr
      have h:=mem_range.mp hr;simp [distCost,h,show ¬ R<r by omega]
    have recw : (∑v∈range (R+1),(R+1-v:ℕ)*H v)=
      (∑v∈range R,(R-v:ℕ)*H v)+∑v∈range (R+1),H v := by
      rw [sum_range_succ,sum_range_succ H,←add_assoc]
      have step : ∀v∈range R,((R+1-v:ℕ):ℝ)*H v=((R-v:ℕ):ℝ)*H v+H v := by
        intro v h
        have e : R+1-v=(R-v)+1:=by have :=mem_range.mp h;omega
        rw [e,Nat.cast_add,Nat.cast_one];ring
      rw [sum_congr rfl step,sum_add_distrib];simp
    have tail := sum_range_add_sum_Ico H (show 1≤R+1 by omega)
    simp only [sum_range_one] at tail
    simp only [sum_range_succ (f:=fun r=>∑s∈range (R+1),distCost H r s)]
    simp_rw [sum_range_succ (f:=fun s=>distCost H _ s)]
    rw [sum_add_distrib,cols,rows,ih,recw]
    simp only [distCost,lt_irrefl,if_false,Nat.sub_self,Nat.cast_add,Nat.cast_one]
    linarith only [tail]

theorem truncated {T P R : ℕ} (positive : 0<T) (rpos : 0<R) (rsmall : R≤P)
    (A B : Finset ℕ) (a b : ℕ→ℂ) (asub : A⊆Ico T (2*T)) (bsub : B⊆Ico P (2*P))
    (ab : ∀m∈A,‖a m‖≤1) (bb : ∀u∈B,‖b u‖≤1) (t : ℝ) :
    (R:ℝ)^2 * ‖∑m∈A,a m*∑u∈B,shortRow t b m u‖^2 ≤
    (A.card:ℝ)*(P+R-1:ℕ)*((R:ℝ)*B.card*T+
      2*∑v∈Ico 1 R,(R-v:ℕ)*lag T B t v) := by
  let a':=fun m=>if m∈A then a m else 0
  let f:=row B b t
  have diff:=differencing T P R rpos rsmall a' f
  have long (m : ℕ) : (∑u∈Ico P (2*P),f m u)=∑u∈B,shortRow t b m u := by
    simp only [f,row,sum_ite_mem,inter_eq_right.mpr bsub]
  simp_rw [long] at diff
  have short : (∑m∈Ico T (2*T),a' m*∑u∈B,shortRow t b m u)=∑m∈A,a m*∑u∈B,shortRow t b m u := by
    simp only [a',ite_mul,zero_mul,sum_ite_mem,inter_eq_right.mpr asub]
  rw [short] at diff
  change (R:ℝ)^2*‖∑m∈A,a m*∑u∈B,shortRow t b m u‖^2≤((∑m∈Ico T (2*T),‖a' m‖^2)*(P+R-1:ℕ)) *
      (∑r∈range R,∑s∈range R,corr T P R B b t r s) at diff
  have size : (∑m∈Ico T (2*T),‖a' m‖^2)≤(A.card:ℝ) := by
    have z : ∀m,‖a' m‖^2=if m∈A then ‖a m‖^2 else 0 := by intro m;by_cases h:m∈A <;>simp [a',h]
    simp_rw [z]
    rw [sum_ite_mem,inter_eq_right.mpr asub]
    calc
      _≤∑m∈A,(1:ℝ):=sum_le_sum fun m h=>by nlinarith [ab m h,norm_nonneg (a m)]
      _=_:=by simp
  let H:=lag T B t
  have major : (∑r∈range R,∑s∈range R,corr T P R B b t r s) ≤
      ∑r∈range R,∑s∈range R,distCost H r s := by
    refine sum_le_sum (fun r hr=>sum_le_sum (fun s hs=>?_))
    unfold distCost;split_ifs with h
    · rw [comm_corr];exact corr_lag t b bsub bb positive rpos rsmall h.le (mem_range.mp hr)
    · exact corr_lag t b bsub bb positive rpos rsmall (le_of_not_gt h) (mem_range.mp hs)
  have zero : H 0=(B.card:ℝ)*T := by simp [H,lag,pairsAt,innerSum,phase,two_mul]
  have single := sum_range_add_sum_Ico (fun v=>(R-v:ℕ)*H v) (show 1≤R by omega)
  simp only [sum_range_one,Nat.sub_zero] at single
  rw [byGap,←single,zero] at major
  have main : (∑r∈range R,∑s∈range R,corr T P R B b t r s) ≤
      (R:ℝ)*B.card*T+2*∑v∈Ico 1 R,(R-v:ℕ)*H v := by linarith only [major]
  apply le_trans diff
  apply (mul_le_mul_of_nonneg_left main (show 0≤(∑m∈Ico T (2*T),‖a' m‖^2)*(P+R-1:ℕ) by positivity)).trans
  apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right size (by positivity))
  apply add_nonneg (by positivity)
  apply mul_nonneg (by norm_num)
  exact sum_nonneg fun v _=>mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun l _=>norm_nonneg _)

end
end LegendreP2.TruncatedDifference
