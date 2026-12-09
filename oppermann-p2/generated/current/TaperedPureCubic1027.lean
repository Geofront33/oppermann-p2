import PureMarkCubicMoment

/-! The phase polynomial for the pure mark tapered spatial cap. -/

namespace OppermannP2.TaperedPureCubic1027

open Finset Real
open PrefixCrossedMomentsAudit (dyad)
open private dyad_pos dyad_add from OppermannP2.Analytic.HeadTail.PrefixCrossedMomentsAudit

noncomputable section

open PureMarkCubicMoment (q g0 g1 g2 g3 r0 r1 r2)
open private q_cap from PureMarkCubicMoment

abbrev linear : ℝ := 3*r1
abbrev quadratic : ℝ := 9*r2

def areaEnvelope (x : ℝ) : ℝ := r0+linear*x+quadratic*x^2

def c0 (a : ℝ) : ℝ := a*r0*g0+(r0+a*linear)*g1+(linear+a*quadratic)*g2+quadratic*g3
def c1 (a : ℝ) : ℝ := (r0+a*linear)*g0+2*(linear+a*quadratic)*g1+3*quadratic*g2
def c2 (a : ℝ) : ℝ := (linear+a*quadratic)*g0+3*quadratic*g1
def c3 : ℝ := quadratic*g0

private def potential (a f : ℝ) : ℝ := c0 a+c1 a*f+c2 a*f^2+c3*f^3

private theorem potential_nonneg {a f : ℝ} (a0 : 0 ≤ a) (f0 : 0 ≤ f) :
    0 ≤ potential a f := by
  unfold potential c0 c1 c2 c3 r0 linear quadratic r1 r2 g0 g1 g2 g3 q
  positivity

private theorem step (a f : ℝ) :
    potential a f = (a+f)*areaEnvelope f+q*potential a (f+1) := by
  unfold potential c0 c1 c2 c3 areaEnvelope r0 linear quadratic g0 g1 g2 g3 q
  ring

private theorem partial_sum (a f : ℝ) (n : ℕ) :
    (∑ k∈range n,q^k*((a+(f+k))*areaEnvelope (f+k)))+q^n*potential a (f+n) = potential a f := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, Nat.cast_succ, pow_succ]
    have p := step a (f+n)
    rw [show f+((n:ℝ)+1)=(f+n)+1 by ring]
    linear_combination ih - q^n*p

private theorem phase (a f : ℝ) (age : 2.49 ≤ a) (f0 : 0 ≤ f) :
    potential a f ≤ c0 a*exp (log 2*f/2) := by
  have a0 : 0 ≤ a := by linarith only [age]
  let β : ℝ := 0.3465
  have c01 : c1 a ≤ c0 a*β := by
    norm_num [β,c0,c1,g0,g1,g2,g3,r0,linear,quadratic,r1,r2,q]
    linarith only [age]
  have c02 : c2 a ≤ c0 a*(β^2/2) := by
    norm_num [β,c0,c2,g0,g1,g2,g3,r0,linear,quadratic,r1,r2,q]
    linarith only [age]
  have c03 : c3 ≤ c0 a*(β^3/6) := by
    norm_num [β,c0,c3,g0,g1,g2,g3,r0,linear,quadratic,r1,r2,q]
    linarith only [age]
  have taylor : 1+β*f+(β*f)^2/2+(β*f)^3/6 ≤ exp (β*f) := by
    have h := sum_le_exp_of_nonneg (x := β*f) (by dsimp [β]; positivity) 4
    norm_num [Finset.sum_range_succ,Nat.factorial_succ] at h
    linarith only [h]
  have c00 : 0 ≤ c0 a := by unfold c0 g0 g1 g2 g3 r0 linear quadratic r1 r2 q; positivity
  have logbeta : β ≤ log (2:ℝ)/2 := by dsimp [β]; linarith only [Real.log_two_gt_d9]
  calc
    _ ≤ c0 a+(c0 a*β)*f+(c0 a*(β^2/2))*f^2+(c0 a*(β^3/6))*f^3 := by
      unfold potential
      gcongr
    _ = c0 a*(1+β*f+(β*f)^2/2+(β*f)^3/6) := by ring
    _ ≤ c0 a*exp (β*f) := mul_le_mul_of_nonneg_left taylor c00
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (by simpa only [div_mul_eq_mul_div] using mul_le_mul_of_nonneg_right logbeta f0)) c00

/-- A single cubic budget for every real shift in the integer long-axis
mesh. The estimate holds for any finite occupied subset. -/
theorem shifted_cubic_sum (S : Finset ℕ) {a f : ℝ} (age : 2.49 ≤ a) (f0 : 0 ≤ f) :
    (∑ k∈S,dyad (-(f+(k:ℝ))/2)*((a+(f+k))*areaEnvelope (f+k))) ≤ c0 a := by
  have a0 : 0 ≤ a := by linarith only [age]
  let u (k : ℕ) := (a+(f+k))*areaEnvelope (f+k)
  have u0 (k : ℕ) : 0 ≤ u k := by unfold u areaEnvelope r0 linear quadratic r1 r2; positivity
  have q0 : 0 ≤ q := by norm_num [q]
  have major (k : ℕ) : dyad (-(f+(k:ℝ))/2) ≤ dyad (-f/2)*q^k := by
    rw [show -(f+(k:ℝ))/2=-f/2+(-(1/2:ℝ))*(k:ℝ) by ring,dyad_add]
    apply mul_le_mul_of_nonneg_left _ (dyad_pos _).le
    have qd := q_cap
    unfold dyad at qd ⊢
    rw [rpow_mul (by norm_num : (0:ℝ) ≤ 2),rpow_natCast]
    exact pow_le_pow_left₀ (by positivity) qd k
  let endpt := S.sup id+1
  have covered : S ⊆ range endpt := fun k hk => mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) hk))
  have subtotal := partial_sum a f endpt
  have remainder : 0 ≤ q^endpt*potential a (f+endpt) :=
    mul_nonneg (pow_nonneg q0 _) (potential_nonneg a0 (by positivity))
  have pay : (∑ k∈range endpt,q^k*u k) ≤ potential a f := by
    change (∑ k∈range endpt,q^k*u k)+_ = _ at subtotal
    linarith only [subtotal,remainder]
  calc
    _ ≤ ∑ k∈S,(dyad (-f/2)*q^k)*u k := sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (major k) (u0 k)
    _ = dyad (-f/2)*(∑ k∈S,q^k*u k) := by simp only [mul_sum,mul_assoc]
    _ ≤ dyad (-f/2)*potential a f := mul_le_mul_of_nonneg_left
      ((sum_le_sum_of_subset_of_nonneg covered (fun k _ _ => mul_nonneg (pow_nonneg q0 k) (u0 k))).trans pay)
      (dyad_pos _).le
    _ ≤ dyad (-f/2)*(c0 a*exp (log 2*f/2)) :=
      mul_le_mul_of_nonneg_left (phase a f age f0) (dyad_pos _).le
    _ = _ := by
      unfold dyad
      rw [rpow_def_of_pos (by norm_num),show log (2:ℝ)*(-f/2) = -(log 2*f/2) by ring,exp_neg]
      rw [←mul_left_comm, inv_mul_cancel₀ (exp_pos _).ne',mul_one]

#print axioms shifted_cubic_sum

end
end OppermannP2.TaperedPureCubic1027
