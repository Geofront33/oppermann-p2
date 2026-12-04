module

public import LegendreP2.DyadicSharpReciprocal
public import LegendreP2.DyadicTruncatedDifference

@[expose] public section

namespace LegendreP2.TruncatedDifference
open Bilinear Finset Real
noncomputable section

def modeSize (T P : ℕ) (t : ℝ) := |t|/((T:ℝ)*P)
def upperFactor (T P R : ℕ) (t : ℝ) :=
  (8/3:ℝ)*(3/2)*sqrt (modeSize T P t)*sqrt ((R:ℝ)/P)
def lowerFactor (T P : ℕ) (t : ℝ) :=
  (8/3:ℝ)*8*T*sqrt (P:ℝ)/sqrt (modeSize T P t)

theorem lag_cell {T P R l v : ℕ} (tp : 0<T) (pp : 0<P) (rp : 0<R) (vp : 0<v)
    (p0 : P≤l) (le : l+v≤2*P) {t : ℝ} (nz : t≠0) :
    ‖innerSum T (t*v/((l:ℝ)*(l+v)))‖≤
      upperFactor T P R t *sqrt ((v:ℝ)/R)+lowerFactor T P t/sqrt v := by
  let F:=modeSize T P t
  let c:=|t| * v/((l:ℝ)*(l+v))
  let z:=c/T
  have t0 : (0:ℝ)<T:=by exact_mod_cast tp
  have p : (0:ℝ)<P:=by exact_mod_cast pp
  have r : (0:ℝ)<R:=by exact_mod_cast rp
  have v0 : (0:ℝ)<v:=by exact_mod_cast vp
  have l0 : (P:ℝ)≤l:=by exact_mod_cast p0
  have ll : (0:ℝ)<l:=p.trans_le l0
  have hi : (l:ℝ)+v≤2*P:=by exact_mod_cast le
  have den : 0<(l:ℝ)*(l+v):=by positivity
  have tpos:=abs_pos.mpr nz
  have fpos : 0<F:=by dsimp [F,modeSize];positivity
  have cp : 0<c:=by dsimp [c];positivity
  have zp : 0<z:=by dsimp [z];positivity
  have op : (P:ℝ)*P≤(l:ℝ)*(l+v) := mul_le_mul l0 (by linarith) p.le ll.le
  have op' : (l:ℝ)*(l+v)≤(2*(P:ℝ))*(2*P) := mul_le_mul (by linarith) hi (by positivity) (by positivity)
  have ub : z≤F*v/P := by
    have hh:=div_le_div_of_nonneg_left (mul_nonneg tpos.le v0.le) (mul_pos p p) op
    apply (div_le_div_of_nonneg_right hh t0.le).trans_eq
    dsimp only [F,modeSize];field_simp <;> ring
  have lb : F*v/(4*P)≤z := by
    have hh:=div_le_div_of_nonneg_left (mul_nonneg tpos.le v0.le) den op'
    apply le_trans _ (div_le_div_of_nonneg_right hh t0.le)
    apply le_of_eq
    dsimp only [F,modeSize];field_simp <;> ring
  have up := sqrt_le_sqrt ub
  have down:=sqrt_le_sqrt lb
  rw [sqrt_div (mul_nonneg fpos.le v0.le),sqrt_mul fpos.le] at up down
  rw [sqrt_mul (by norm_num : (0:ℝ)≤4),show sqrt (4:ℝ)=2 by norm_num] at down
  have phaseBound : ‖innerSum T (t*v/((l:ℝ)*(l+v)))‖≤(8/3:ℝ)*((3/2)*sqrt z+4*T/sqrt z) := by
    by_cases st : 0≤t
    · simpa only [z,c,abs_of_nonneg st] using sharp_reciprocal tp cp
    · have neg : t*v/((l:ℝ)*(l+v))= -c:=by simp only [c,abs_of_neg (lt_of_not_ge st),neg_mul,neg_div,neg_neg]
      rw [neg,negative_inner];exact sharp_reciprocal tp cp
  have downPos : 0<sqrt F*sqrt (v:ℝ)/(2*sqrt (P:ℝ)):=by positivity
  have deducted:=div_le_div_of_nonneg_left (show (0:ℝ)≤4*T by positivity) downPos down
  have upperR : sqrt F*sqrt (v:ℝ)/sqrt P=sqrt F*sqrt ((R:ℝ)/P)*sqrt ((v:ℝ)/R) := by
    rw [sqrt_div r.le,sqrt_div v0.le];field_simp <;> ring
  have lowerR : 4*T/(sqrt F*sqrt (v:ℝ)/(2*sqrt (P:ℝ)))=(8*T*sqrt P/sqrt F)/sqrt v := by
    field_simp <;> ring
  rw [upperR] at up
  rw [lowerR] at deducted
  apply phaseBound.trans
  dsimp only [upperFactor,lowerFactor]
  change _≤8/3*(3/2)*sqrt F*sqrt ((R:ℝ)/P)*sqrt ((v:ℝ)/R)+(8/3*8*T*sqrt P/sqrt F)/sqrt v
  apply (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left up (by norm_num : (0:ℝ)≤3/2)) deducted) (by norm_num : (0:ℝ)≤8/3)).trans_eq
  ring

end
end LegendreP2.TruncatedDifference
