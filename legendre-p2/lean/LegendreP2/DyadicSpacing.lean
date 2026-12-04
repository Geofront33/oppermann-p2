module

public import LegendreP2.ExceptionalAppendix

@[expose] public section

namespace LegendreP2.DyadicSpacing
noncomputable section
open Finset

def positive (R v : ℕ) := (1-(v:ℝ)/R)*Real.sqrt ((v:ℝ)/R)
def negative (R v : ℕ) := (1-(v:ℝ)/R)/Real.sqrt v
def gaps (B : Finset ℕ) (u R : ℕ) := (Ico 1 R).filter (fun v=>u+v∈B)

private def g (r : ℝ) (i : ℕ) := (r-i)*Real.sqrt i
private def p (r : ℝ) (i : ℕ) := 20*r*(Real.sqrt i)^3-12*(Real.sqrt i)^5
private def h (r : ℝ) (i : ℕ) := (r-i)/Real.sqrt i
private def q (r : ℝ) (i : ℕ) := 6*r*Real.sqrt i-2*(Real.sqrt i)^3

private theorem positive_step {r : ℝ} (hr : 0≤r) (i : ℕ) :
    15*(g r i+g r (i+1)) ≤ p r (i+1)-p r i := by
  let x:=Real.sqrt (i:ℝ)
  let y:=Real.sqrt ((i+1:ℕ):ℝ)
  have xp:0≤x:=Real.sqrt_nonneg _
  have yp:0≤y:=Real.sqrt_nonneg _
  have diff:0≤y-x:=sub_nonneg.mpr (Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ i))
  have xs : x^2=i := Real.sq_sqrt (Nat.cast_nonneg _)
  have ys : y^2=((i+1:ℕ):ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have unit : y^2-x^2=1 := by rw [ys,xs];push_cast;ring
  change 15*((r-i)*x+(r-((i+1:ℕ):ℝ))*y) ≤ 20*r*y^3-12*y^5-(20*r*x^3-12*x^5)
  rw [←xs,←ys]
  calc
    _ = 15*(y^2-x^2)*((r-x^2)*x+(r-y^2)*y) := by rw [unit];ring
    _ ≤ _ := by
      have pos : 0≤5*r+3*x^2+9*x*y+3*y^2 := by positivity
      nlinarith only [mul_nonneg (pow_nonneg diff 3) pos]

private theorem negative_step {r : ℝ} (hr : 0≤r) (i : ℕ) :
    3*h r (i+1) ≤ q r (i+1)-q r i := by
  let x:=Real.sqrt (i:ℝ)
  let y:=Real.sqrt ((i+1:ℕ):ℝ)
  have xp:0≤x:=Real.sqrt_nonneg _
  have yp:0<y:=Real.sqrt_pos.mpr (by positivity)
  have xs : x^2=i := Real.sq_sqrt (Nat.cast_nonneg _)
  have ys : y^2=((i+1:ℕ):ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have unit : y^2-x^2=1 := by rw [ys,xs];push_cast;ring
  change 3*((r-((i+1:ℕ):ℝ))/y) ≤ 6*r*y-2*y^3-(6*r*x-2*x^3)
  rw [←ys,←mul_div_assoc,div_le_iff₀ yp]
  calc
    _ = 3*(y^2-x^2)*(r-y^2) := by rw [unit];ring
    _ ≤ _ := by
      have pos : 0≤3*r+2*x*y+y^2 := by positivity
      nlinarith only [mul_nonneg (sq_nonneg (y-x)) pos]

private theorem telescope (f : ℕ→ℝ) (j : ℕ) : ∑i∈range j,(f (i+1)-f i)=f j-f 0 := by
  induction j with
  | zero=>simp
  | succ j ih=>rw [sum_range_succ,ih];ring

private theorem shift (f : ℕ→ℝ) {R : ℕ} (fR : f R=0) (f0 : f 0=0) :
    (∑i∈range R,f (i+1))=∑i∈range R,f i := by
  have eq:=sum_range_succ' f R
  rw [sum_range_succ,fR,f0] at eq
  simpa using eq.symm

theorem ordinary {R : ℕ} (hR : 1≤R) (B : Finset ℕ) (u : ℕ) :
    (∑v∈gaps B u R,positive R v) ≤ R*(4/15:ℝ) ∧
    (∑v∈gaps B u R,negative R v) ≤ Real.sqrt R*(4/3:ℝ) := by
  let r:ℝ:=R
  have rp:0<r := by dsimp [r];exact_mod_cast (show 0<R by omega)
  have sp:=Real.sqrt_pos.mpr rp
  have ss:=Real.sq_sqrt rp.le
  have sub:gaps B u R⊆range R := fun v hv=>mem_range.mpr (mem_Ico.mp (mem_filter.mp hv).1).2
  have plus := sum_le_sum (s:=range R) (fun i _=>positive_step rp.le i)
  have minus := sum_le_sum (s:=range R) (fun i _=>negative_step rp.le i)
  rw [telescope,←mul_sum,sum_add_distrib,shift (g r) (by simp [g,r]) (by simp [g])] at plus
  rw [telescope,←mul_sum,shift (h r) (by simp [h,r]) (by simp [h])] at minus
  have restr (f : ℕ→ℝ) (good : ∀v∈range R,0≤f v) : (∑v∈gaps B u R,f v)≤∑v∈range R,f v :=
    sum_le_sum_of_subset_of_nonneg sub (fun v hv _=>good v hv)
  have raw (v : ℕ) (hv : v∈range R) : 0≤r-v := by
    exact sub_nonneg.mpr (by dsimp [r];exact_mod_cast (mem_range.mp hv).le)
  have a:=restr (g r) (fun v hv=>mul_nonneg (raw v hv) (Real.sqrt_nonneg _))
  have b:=restr (h r) (fun v hv=>div_nonneg (raw v hv) (Real.sqrt_nonneg _))
  have p0 : p r 0=0 := by simp [p]
  have q0 : q r 0=0 := by simp [q]
  rw [p0,sub_zero] at plus;rw [q0,sub_zero] at minus
  change _≤20*r*(Real.sqrt r)^3-12*(Real.sqrt r)^5 at plus
  change _≤6*r*Real.sqrt r-2*(Real.sqrt r)^3 at minus
  have pp (v : ℕ) : positive R v=g r v/(r*Real.sqrt r) := by
    unfold positive g;rw [Real.sqrt_div (Nat.cast_nonneg v)];change (1-(v:ℝ)/r)*(Real.sqrt v/Real.sqrt r)=_
    field_simp
  have nn (v : ℕ) : negative R v=h r v/r := by
    unfold negative h;change (1-(v:ℝ)/r)/Real.sqrt v=_
    rw [show (1-(v:ℝ)/r)=(r-v)/r by field_simp];ring
  simp_rw [pp,nn];rw [←sum_div,←sum_div]
  constructor
  · apply (div_le_iff₀ (mul_pos rp sp)).mpr
    change _≤r*(4/15)*(r*Real.sqrt r)
    rw [show (Real.sqrt r)^3=r*Real.sqrt r by rw [pow_succ,ss],
      show (Real.sqrt r)^5=r^2*Real.sqrt r by rw [show (5:ℕ)=2*2+1 by decide,pow_succ,pow_mul,ss]] at plus
    linarith only [a,plus]
  · apply (div_le_iff₀ rp).mpr
    nlinarith only [minus,b,show (Real.sqrt r)^3=r*Real.sqrt r by rw [pow_succ,ss]]

end
end LegendreP2.DyadicSpacing
