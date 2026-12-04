module

public import LegendreP2.NestedConstant
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace LegendreP2.NestedTau
open Finset
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000
noncomputable section

/-- Entries of Table 2, with Lemma 8 for indices beyond 500. -/
def c (n : ℕ) : ℚ := if n≤1 then 1 else if n≤2 then 0.33 else if n≤3 then 0.39 else if n≤4 then 0.45
  else if n≤5 then 0.51 else if n≤6 then 0.54 else if n≤7 then 0.57 else if n≤8 then 0.58
  else if n≤10 then 0.61 else if n≤12 then 0.63 else if n≤13 then 0.64 else if n≤14 then 0.65
  else if n≤18 then 0.66 else if n≤20 then 0.67 else if n≤26 then 0.68 else if n≤34 then 0.69
  else if n≤46 then 0.70 else if n≤82 then 0.71 else if n≤345 then 0.72 else if n≤500 then 0.73 else 0.9607

def cp (j : ℕ) := c (j+1)^j

def kappa : Fin 6 → ℚ := ![0.9607,0.9557,0.9457,0.9261,0.8914,0.8349]
def eps : ℚ := 0.00012

def lowGamma : Fin 6 → ℚ := ![1,1,1,1,1,3.62]
def highGamma : Fin 6 → ℚ := ![1.222,1.492,1.823,2.226,2.719,3.625]

/-- γ for bands starting at 2,2.2,2.4,2.6,2.8,3. The correction uses
s₀+0.2 in bounding h(s−1)/h(s), as the interval in (22) requires. -/
def gamma (corrected : Bool) (i : Fin 6) : ℝ := if i=5 then 4*Real.exp 1/3 else Real.exp (((i.val:ℝ)+(if corrected then 1 else 0))/5)

def normal {K : Type*} [Field K] (e k g a x y : K) := (k+(g+k)*e)*a+2*g*x+2*y
def special {K : Type*} [Field K] (e a x y : K) :=
  ((0.9214:ℚ)+(5+4*e)*e)*a+6*(1+e)*x+2*(2+e)*y
def maxSix {K : Type*} [LinearOrder K] (v : Fin 6→K) := max (v 0) (max (v 1) (max (v 2) (max (v 3) (max (v 4) (v 5)))))

/-- BJS (31) after distributing τₙ₋₁, so no division by a tiny number is
needed. The index `n` here is the conventional n (starting at 2). -/
def step {K : Type*} [Field K] [LinearOrder K] (e : K) (g : Fin 6 → K) (n : ℕ) (a x y : K) :=
  let v := fun i => normal e (kappa i:K) (g i) a x y
  if n%2=0 then maxSix v else max (v 5) (special e a x y)

/-- τ(j) here denotes BJS τ_{j+1}, with τ(0)=3. -/
def tau (e : ℝ) (g : Fin 6 → ℝ) : ℕ → ℝ
  | 0 => 3
  | j+1 => step e g (j+2) (tau e g j) (cp j:ℝ) (cp (j+1):ℝ)

private theorem c_tail {n : ℕ} (hn : 500<n) : c n=0.9607 := by simp (disch := omega) only [c,if_neg]

private theorem c_nonneg (n : ℕ) : 0≤c n := by
  by_cases h : n≤500
  · exact (by decide +kernel : ∀ i : Fin 501, 0≤c i) ⟨n,by omega⟩
  · rw [c_tail (by omega)]; norm_num

theorem cp_pos (j : ℕ) : (0:ℝ)≤(cp j:ℝ) := by
  exact_mod_cast (pow_nonneg (c_nonneg (j+1)) j)

private theorem kpos (i : Fin 6) : (0:ℝ)≤(kappa i:ℝ) := by fin_cases i <;> norm_num [kappa]

private theorem normal_mono {e E k g G a A x y : ℝ} (ep : 0≤e) (he : e≤E) (hk : 0≤k) (hg : 0≤g) (ha : 0≤a)
    (hg' : g≤G) (ha' : a≤A) (hx : 0≤x) : normal e k g a x y≤normal E k G A x y := by
  have Gp := hg.trans hg'
  have Ep := ep.trans he
  have Ap := ha.trans ha'
  unfold normal; gcongr

private theorem special_mono {e E a A x y : ℝ} (ep : 0≤e) (he : e≤E) (ap : 0≤a) (ha : a≤A) (xp : 0≤x) (yp : 0≤y) :
    special e a x y≤special E A x y := by
  have Ep := ep.trans he; have Ap := ap.trans ha
  unfold special; push_cast; gcongr

theorem step_mono {e E : ℝ} {g G : Fin 6→ℝ} {n : ℕ} {a A x y : ℝ} (ep : 0≤e) (he : e≤E)
    (gp : ∀ i, 0≤g i) (ap : 0≤a) (hx : 0≤x) (hy : 0≤y) (hg : ∀ i,g i≤G i) (ha : a≤A) : step e g n a x y≤step E G n A x y := by
  have h (i) := normal_mono ep he (kpos i) (gp i) ap (hg i) ha hx (y:=y)
  simp only [step]; split
  · exact max_le_max (h 0) (max_le_max (h 1) (max_le_max (h 2) (max_le_max (h 3) (max_le_max (h 4) (h 5)))))
  · exact max_le_max (h 5) (special_mono ep he ap ha hx hy)

theorem tau_pos {e : ℝ} {g : Fin 6 → ℝ} (ep : 0≤e) (h : ∀ i,0≤g i) (j : ℕ) : 0≤tau e g j := by
  induction j with
  | zero => norm_num [tau]
  | succ j ih =>
    have x:=cp_pos j; have y:=cp_pos (j+1)
    have h0 (i) : 0≤normal e (kappa i:ℝ) (g i) (tau e g j) (cp j:ℝ) (cp (j+1):ℝ) := by
      unfold normal; have kg := kpos i; have gpos:=h i; positivity
    rw [tau]; simp only [step]; split
    · exact (h0 0).trans (le_max_left ..)
    · exact (h0 5).trans (le_max_left ..)

/-- At fixed nonnegative gamma entries, each term grows with epsilon. -/
theorem tau_mono_epsilon {e E : ℝ} {g : Fin 6 → ℝ} (ep : 0≤e) (le : e≤E)
    (gp : ∀ i,0≤g i) (j : ℕ) : tau e g j≤tau E g j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    exact step_mono ep le gp (tau_pos ep gp j) (cp_pos j) (cp_pos (j+1)) (fun _ => le_rfl) ih

theorem step_cast (e : ℚ) (g : Fin 6 → ℚ) (n : ℕ) (a x y : ℚ) :
    ((step e g n a x y:ℚ):ℝ)=step (e:ℝ) (fun i => (g i:ℝ)) n a x y := by
  unfold step; split <;> simp [normal,special,maxSix]

private def high : Array ℕ := #[
    3000000, 10416306, 12192509, 12292079, 12150738, 11933572, 11415481, 11097823, 10441376, 10104007, 9425468, 9093998,
    8440793, 8130217, 7530151, 7247390, 6699066, 6442427, 5948013, 5718615, 5277327, 5073011, 4679967, 4498057,
    4148435, 3986852, 3676526, 3533249, 3258047, 3130977, 2886947, 2774303, 2557997, 2458165, 2266479, 2178021,
    2008169, 1929785, 1779279, 1709825, 1576467, 1514928, 1396768, 1342243, 1237551, 1189240, 1096481, 1053678,
    971493, 933569, 860752, 827151, 762634, 732863, 675700, 649323, 598676, 575305, 530432, 509725,
    469967, 451621, 416395, 400140, 368930, 354528, 326875, 314115, 289615, 278309, 256601, 246584,
    227351, 218476, 201435, 193572, 178474, 171507, 158130, 151957, 140105, 134636, 124135, 119290,
    109986, 105693, 97449, 93645, 86341, 82971, 76500, 73514, 67780, 65134, 60054, 57710,
    53209, 51132, 47144, 45304, 41771, 40141, 37011, 35567, 32793, 31513, 29055, 27921,
    25744, 24740, 22811, 21921, 20212, 19423, 17909, 17210, 15868, 15249, 14060, 13512,
    12459, 11973, 11040, 10610, 9783, 9402, 8669, 8331, 7682, 7383, 6808, 6543,
    6033, 5798, 5346, 5138, 4738, 4554, 4199, 4036, 3722, 3577, 3298, 3170,
    2923, 2809, 2590, 2489, 2295, 2206, 2034, 1955, 1803, 1733, 1598, 1536,
    1417, 1362, 1256, 1207, 1113, 1070, 987, 949, 875, 841, 776, 746,
    688, 662, 611, 588, 543, 522, 482, 464, 428, 412, 380, 366,
    338, 325, 300, 289, 267, 257, 237, 228, 211, 203, 188, 181,
    167, 161, 149, 144, 133, 128, 119, 115]
private def low : Array ℕ := #[
    3000000, 10404700, 12175290, 12183251, 12043005, 11796851, 11282303, 10951661, 10300022, 9956960, 9283905, 8951156,
    8303714, 7994217, 7399958, 7119019, 6576433, 6322282, 5833444, 5606661, 5170740, 4969031, 4581114, 4401770,
    4057016, 3897896, 3592169, 3451215, 3180339, 3055455, 2815482, 2704883, 2492367, 2394440, 2206287, 2119598]
private def row (A : Array ℕ) (j : ℕ) : ℚ := ((A[j]?.getD 0:ℕ):ℚ)/1000000

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem high_checked : ∀ j : Fin 199, step eps highGamma (j.val+2) (row high j) (cp j) (cp (j.val+1))≤row high (j.val+1) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem low_checked : ∀ j : Fin 35, row low (j.val+1) ≤ step 0 lowGamma (j.val+2) (row low j) (cp j) (cp (j.val+1)) := by decide +kernel

private theorem finite_high {g : Fin 6→ℝ} (gp : ∀ i,0≤g i) (gamma_hi : ∀ i,g i≤(highGamma i:ℝ)) (j : ℕ) (hj : j<200) :
    tau (eps:ℝ) g j≤(row high j:ℝ) := by
  induction j with
  | zero => rw [tau]; exact_mod_cast (show (3:ℚ)≤row high 0 by decide +kernel)
  | succ j ih =>
    have prev := ih (by omega)
    have cert := high_checked ⟨j,by omega⟩
    have lift := Rat.cast_le (K:=ℝ) |>.mpr cert
    rw [step_cast] at lift
    exact (step_mono (by norm_num [eps]) le_rfl gp (tau_pos (by norm_num [eps]) gp j) (cp_pos j) (cp_pos (j+1)) gamma_hi prev).trans lift

private theorem finite_low {e : ℝ} (ep : 0≤e) {g : Fin 6→ℝ} (gamma_lo : ∀ i,(lowGamma i:ℝ)≤g i) (j : ℕ) (hj : j<36) :
    (row low j:ℝ)≤tau e g j := by
  induction j with
  | zero => rw [tau]; exact_mod_cast (show row low 0≤(3:ℚ) by decide +kernel)
  | succ j ih =>
    have prev := ih (by omega)
    have cert := low_checked ⟨j,by omega⟩
    have lift := Rat.cast_le (K:=ℝ) |>.mpr cert
    rw [step_cast] at lift
    simp only [Rat.cast_zero] at lift
    exact lift.trans (step_mono le_rfl ep (fun i => by fin_cases i <;> norm_num [lowGamma])
      (by unfold row; positivity) (cp_pos j) (cp_pos (j+1)) gamma_lo prev)

private theorem gamma_lo (corr : Bool) (i : Fin 6) : (lowGamma i:ℝ)≤gamma corr i := by
  have lower : lowGamma i=(if i=5 then 3.62 else 1) := (by decide +kernel : ∀ i, lowGamma i=(if i=5 then 3.62 else 1)) i
  rw [lower,gamma]; split_ifs <;> push_cast
  · linarith only [Real.exp_one_gt_d9]
  all_goals apply Real.one_le_exp; positivity

/-- Already before layer 37 the coefficients in (31) exceed both numbers
in Table 1, even when the smaller printed γ in Lemma 9 is used. -/
theorem published_sums_exceeded {e : ℝ} (ep : 0≤e) (corr : Bool) :
    (109:ℝ)<∑ j ∈ range 18,tau e (gamma corr) (2*j) ∧ (110:ℝ)<∑ j ∈ range 18,tau e (gamma corr) (2*j+1) := by
  have o : (109:ℚ)<∑ j ∈ range 18,row low (2*j) := by decide +kernel
  have e : (110:ℚ)<∑ j ∈ range 18,row low (2*j+1) := by decide +kernel
  constructor
  · apply lt_of_lt_of_le (b:=∑ j ∈ range 18,(row low (2*j):ℝ)) (by exact_mod_cast o)
    exact sum_le_sum (fun j h => finite_low ep (gamma_lo corr) _ (by have := mem_range.mp h; omega))
  · apply lt_of_lt_of_le (b:=∑ j ∈ range 18,(row low (2*j+1):ℝ)) (by exact_mod_cast e)
    exact sum_le_sum (fun j h => finite_low ep (gamma_lo corr) _ (by have := mem_range.mp h; omega))

theorem gamma_hi (corr : Bool) (i : Fin 6) : gamma corr i≤(highGamma i:ℝ) := by
  by_cases top : i=5
  · subst i; rw [gamma,if_pos rfl,show highGamma 5=3.625 by decide +kernel]; norm_num; linarith only [Real.exp_one_lt_d9]
  have pos : 0≤highGamma i := (by decide +kernel : ∀ i,0≤highGamma i) i
  have cert : (2.718282:ℚ)^(i.val+1)≤(highGamma i)^5 :=
    (by decide +kernel : ∀ i : Fin 6,i≠5 → (2.718282:ℚ)^(i.val+1)≤(highGamma i)^5) i top
  have eqv : (Real.exp (((i.val:ℝ)+1)/5))^5=(Real.exp 1)^(i.val+1) := by
    rw [←Real.exp_nat_mul,←Real.exp_nat_mul]; congr 1; push_cast; ring
  have bound := (pow_le_pow_left₀ (Real.exp_pos 1).le (show Real.exp 1≤2.718282 by linarith only [Real.exp_one_lt_d9]) (i.val+1)).trans
    (by have h := (Rat.cast_le (K:=ℝ)).mpr cert; push_cast at h; norm_num at h ⊢; exact h : (2.718282:ℝ)^(i.val+1)≤(highGamma i:ℝ)^5)
  rw [←eqv] at bound
  have hi : Real.exp (((i.val:ℝ)+1)/5) ≤ (highGamma i:ℝ) := by
    by_contra! no; exact (not_lt.mpr bound) (pow_lt_pow_left₀ no (by exact_mod_cast pos) (by decide))
  rw [gamma,if_neg top]
  apply le_trans _ hi; apply Real.exp_le_exp.mpr; cases corr <;> simp
  all_goals linarith

theorem gamma_pos (corr : Bool) (i : Fin 6) : 0≤gamma corr i :=
  le_trans (b:=(lowGamma i:ℝ)) (by exact_mod_cast (by decide +kernel : ∀ i,0≤lowGamma i) i) (gamma_lo corr i)

private theorem cp_tail (j : ℕ) (hj : 199≤j) : cp j≤(0.000001:ℚ)*0.99^(j-199) := by
  unfold cp
  by_cases h : j<500
  · have cu : c (j+1)≤0.73 := (by decide +kernel : ∀ i : Fin 501, 1 < i.val → c i≤0.73) ⟨j+1,by omega⟩ (by change 1<j+1; omega)
    calc
      _≤(0.73:ℚ)^j := pow_le_pow_left₀ (c_nonneg _) cu _
      _=0.73^199*0.73^(j-199) := by rw [←pow_add,Nat.add_sub_of_le hj]
      _≤_ := mul_le_mul (by decide +kernel) (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity) (by norm_num)
  · rw [c_tail (by omega)]
    have add : j-199 = 301+(j-500) := by omega
    calc
      (0.9607:ℚ)^j=0.9607^500*0.9607^(j-500) := by rw [←pow_add]; congr 1; omega
      _≤(0.000001*0.99^301)*0.99^(j-500) := mul_le_mul (by decide +kernel) (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity) (by positivity)
      _=_ := by rw [mul_assoc,←pow_add,←add]

theorem tail_step {g : Fin 6→ℝ} (gh : ∀ i,g i≤(highGamma i:ℝ))
    (n : ℕ) {a x y B : ℝ} (ap : 0≤a) (xp : 0≤x) (_yp : 0≤y) (xb : x≤B) (yb : y≤B) :
    step (eps:ℝ) g n a x y ≤ 0.962*a + 12*B := by
  have bp := xp.trans xb
  have cert : ∀ i,(kappa i+(highGamma i+kappa i)*eps≤0.962 ∧ 2*highGamma i+2≤12) := by decide +kernel
  have he : (0:ℝ)≤(eps:ℝ) := by norm_num [eps]
  have hn (i : Fin 6) : normal (eps:ℝ) (kappa i:ℝ) (g i) a x y≤0.962*a+12*B := by
    obtain ⟨A,G⟩ := cert i
    have A' : (kappa i:ℝ)+((highGamma i:ℝ)+(kappa i:ℝ))*(eps:ℝ)≤0.962 := by have h := (Rat.cast_le (K:=ℝ)).mpr A; push_cast at h; norm_num at h ⊢; exact h
    have G' : 2*(highGamma i:ℝ)+2≤12 := by exact_mod_cast G
    have gpos : (0:ℝ)≤(highGamma i:ℝ) := by exact_mod_cast (by decide +kernel : ∀ i,0≤highGamma i) i
    have A'' : (kappa i:ℝ)+(g i+(kappa i:ℝ))*(eps:ℝ)≤0.962 := le_trans (b:=(kappa i:ℝ)+((highGamma i:ℝ)+(kappa i:ℝ))*(eps:ℝ)) (by gcongr; exact gh _) A'
    unfold normal
    linarith only [mul_le_mul_of_nonneg_right A'' ap,mul_le_mul_of_nonneg_right (gh i) xp,
      mul_le_mul_of_nonneg_left xb gpos,mul_le_mul_of_nonneg_right G' bp,yb]
  simp only [step]; split
  · exact max_le (hn 0) (max_le (hn 1) (max_le (hn 2) (max_le (hn 3) (max_le (hn 4) (hn 5)))))
  · apply max_le (hn 5)
    unfold special; norm_num [eps]; nlinarith only [ap,xb,yb,bp]

/-- For all later layers the corrected recurrence is dominated by a
summable geometric series with a fixed ratio 0.99. This bypasses J(499)
and J(502) entirely, retaining the established Table 2 cutoff at 500. -/
theorem tail_tau (corr : Bool) (m : ℕ) : tau (eps:ℝ) (gamma corr) (199+m) ≤ 0.001*(0.99:ℝ)^m := by
  have gp := gamma_pos corr; have gh := gamma_hi corr
  induction m with
  | zero =>
    have base := finite_high gp gh 199 (by decide)
    have value : row high 199≤0.001 := by decide +kernel
    have realv : (row high 199:ℝ)≤0.001 := by have h := (Rat.cast_le (K:=ℝ)).mpr value; norm_num at h ⊢; exact h
    simpa using base.trans realv
  | succ m ih =>
    have first := cp_tail (199+m) (by omega)
    have second := cp_tail (199+m+1) (by omega)
    have xb : (cp (199+m):ℝ)≤0.000001*(0.99:ℝ)^m := by
      simp only [Nat.add_sub_cancel_left] at first; have h := (Rat.cast_le (K:=ℝ)).mpr first; push_cast at h; norm_num at h ⊢; exact h
    have yb : (cp (199+m+1):ℝ)≤0.000001*(0.99:ℝ)^m := by
      have work : cp (199+m+1)≤(0.000001:ℚ)*0.99^m := by
        apply second.trans; apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply pow_le_pow_of_le_one (by norm_num) (by norm_num); omega
      have h := (Rat.cast_le (K:=ℝ)).mpr work; push_cast at h; norm_num at h ⊢; exact h
    rw [Nat.add_succ,tau]
    apply (tail_step gh _ (tau_pos (by norm_num [eps]) gp (199+m)) (cp_pos _) (cp_pos _) xb yb).trans
    rw [pow_succ]
    nlinarith only [ih,pow_nonneg (by norm_num : (0:ℝ)≤0.99) m]

private theorem head_sum (b : ℕ) (hb : b≤1) (corr : Bool) :
    ∑ j ∈ range 100,tau (eps:ℝ) (gamma corr) (2*j+b) ≤ (if b=0 then 133.613 else 137.039) := by
  apply le_trans (b:=∑ j ∈ range 100,(row high (2*j+b):ℝ))
  · exact sum_le_sum (fun j hj => finite_high (gamma_pos corr) (gamma_hi corr) _ (by have := mem_range.mp hj; omega))
  · interval_cases b
    · have cert : ∑ j ∈ range 100,row high (2*j+0) ≤ 133.613 := by decide +kernel
      have h := (Rat.cast_le (K:=ℝ)).mpr cert; push_cast at h; norm_num at h ⊢; exact h
    · have cert : ∑ j ∈ range 100,row high (2*j+1) ≤ 137.039 := by decide +kernel
      have h := (Rat.cast_le (K:=ℝ)).mpr cert; push_cast at h; norm_num at h ⊢; exact h

/-- Verified upper bounds on all partial sums, for the corrected or the
printed γ coefficients at the manuscript ε. In particular the corrected
constants 134 (odd layers) and 138 (even layers) cover the infinite tail. -/
theorem repaired_sums (corr : Bool) (N : ℕ) :
    (∑ j ∈ range N,tau (eps:ℝ) (gamma corr) (2*j)) ≤ 134 ∧
    (∑ j ∈ range N,tau (eps:ℝ) (gamma corr) (2*j+1)) ≤ 138 := by
  have gp := gamma_pos corr
  have calc' (b : ℕ) (hb : b≤1) : ∑ j ∈ range N,tau (eps:ℝ) (gamma corr) (2*j+b) ≤ (if b=0 then 133.613 else 137.039)+0.1 := by
    apply le_trans (b:=∑ j ∈ range (100+N),tau (eps:ℝ) (gamma corr) (2*j+b))
    · exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun j _ _ => tau_pos (by norm_num [eps]) gp _)
    rw [sum_range_add]
    apply add_le_add (head_sum b hb corr)
    calc
      _ ≤ ∑ j ∈ range N, (0.001:ℝ)*0.99^j := by
        apply sum_le_sum; intro j _
        have eqj : 2*(100+j)+b=199+(1+2*j+b) := by omega
        rw [eqj]
        exact (tail_tau corr _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) (by norm_num))
      _ ≤ _ := by
        rw [←mul_sum,geom_sum_eq (by norm_num : (0.99:ℝ)≠1)]
        have alg (x : ℝ) : 0.001*((x-1)/(0.99-1))=0.1-0.1*x := by ring
        rw [alg]; linarith only [pow_nonneg (by norm_num : (0:ℝ)≤0.99) N]
  have odd := calc' 0 (by decide); have even := calc' 1 (by decide); norm_num at odd even; constructor <;> linarith

/-- The two infinite positive tau series converge, with concrete corrected bounds. -/
theorem repaired_tsum (corr : Bool) :
    (∑' j : ℕ,tau (eps:ℝ) (gamma corr) (2*j)) ≤ 134 ∧
    (∑' j : ℕ,tau (eps:ℝ) (gamma corr) (2*j+1)) ≤ 138 := by
  have pos := tau_pos (by norm_num [eps] : (0:ℝ)≤(eps:ℝ)) (gamma_pos corr)
  exact ⟨Real.tsum_le_of_sum_range_le (fun _ => pos _) (fun n => (repaired_sums corr n).1),
    Real.tsum_le_of_sum_range_le (fun _ => pos _) (fun n => (repaired_sums corr n).2)⟩

/-- Both series in BJS Proposition 13 are summable in ℝ. -/
theorem repaired_summable (corr : Bool) : Summable (fun j : ℕ => tau (eps:ℝ) (gamma corr) (2*j)) ∧
    Summable (fun j : ℕ => tau (eps:ℝ) (gamma corr) (2*j+1)) := by
  have pos := tau_pos (by norm_num [eps] : (0:ℝ)≤(eps:ℝ)) (gamma_pos corr)
  exact ⟨summable_of_sum_range_le (fun _ => pos _) (fun n => (repaired_sums corr n).1),
    summable_of_sum_range_le (fun _ => pos _) (fun n => (repaired_sums corr n).2)⟩

/-- Genuine intervals for the infinite sums at the paper's epsilon. -/
theorem tsum_intervals (corr : Bool) :
    (109 < ∑' j : ℕ,tau (eps:ℝ) (gamma corr) (2*j)) ∧ (∑' j : ℕ,tau (eps:ℝ) (gamma corr) (2*j)) ≤ 134 ∧
    (110 < ∑' j : ℕ,tau (eps:ℝ) (gamma corr) (2*j+1)) ∧ (∑' j : ℕ,tau (eps:ℝ) (gamma corr) (2*j+1)) ≤ 138 := by
  have p : (0:ℝ)≤(eps:ℝ) := by norm_num [eps]
  have ⟨a,b⟩ := published_sums_exceeded p corr
  have ⟨so,se⟩ := repaired_summable corr
  have ⟨ho,he⟩ := repaired_tsum corr
  exact ⟨a.trans_le (so.sum_le_tsum _ (fun j _ => tau_pos p (gamma_pos corr) _)),ho,
    b.trans_le (se.sum_le_tsum _ (fun j _ => tau_pos p (gamma_pos corr) _)),he⟩

theorem step_positive {e a x y : ℝ} {g : Fin 6→ℝ} (n : ℕ) (ep : 0≤e) (ap : 0<a)
    (xp : 0≤x) (yp : 0≤y) (gp : ∀ i,0≤g i) : 0<step e g n a x y := by
  have pos (i : Fin 6) : 0<normal e (kappa i:ℝ) (g i) a x y := by
    have kap : (0:ℝ)<(kappa i:ℝ) := by exact_mod_cast (by decide +kernel : ∀ i,0<kappa i) i
    have h := gp i
    unfold normal; positivity
  simp only [step]; split
  · exact (pos 0).trans_le (le_max_left ..)
  · exact (pos 5).trans_le (le_max_left ..)

/-- Every τ in the literal quotient recurrence is positive. -/
theorem tau_positive {e : ℝ} (ep : 0≤e) (corr : Bool) (j : ℕ) : 0<tau e (gamma corr) j := by
  induction j with
  | zero => norm_num [tau]
  | succ j ih => exact step_positive _ ep ih (cp_pos _) (cp_pos _) (gamma_pos corr)

/-- Literal ξ_{s₀} and ξ̃ of BJS (31), with previous coefficient a and
consecutive Table 2 powers x=c_{n-1}^{n-2}, y=c_n^{n-1}. -/
def xi (e g k a x y : ℝ) := k+(g+k)*e+2*g*x/a+2*y/a
def xiSmall (e a x y : ℝ) := 0.9214+(5+4*e)*e+6*(1+e)*x/a+2*(2+e)*y/a

theorem factor_step {a : ℝ} (ap : 0<a) (e x y : ℝ) (g : Fin 6→ℝ) (n : ℕ) :
    let v:=fun i => xi e (g i) (kappa i) a x y
    step e g n a x y = a*(if n%2=0 then maxSix v else max (v 5) (xiSmall e a x y)) := by
  dsimp only
  have h (i : Fin 6) : normal e (kappa i:ℝ) (g i) a x y=a*xi e (g i) (kappa i) a x y := by
    unfold normal xi; field_simp
  have sp : special e a x y=a*xiSmall e a x y := by unfold special xiSmall; push_cast; field_simp
  simp only [step,maxSix]; split <;> simp only [h,sp,mul_max_of_nonneg _ _ ap.le] <;> rfl

/-- Equality with the exact printed form τ_{n-1} max ξ, including the
six even alternatives and the two odd alternatives in (31). -/
theorem literal31 {e : ℝ} (ep : 0≤e) (corr : Bool) (j : ℕ) :
    let a := tau e (gamma corr) j
    let x := (cp j:ℝ)
    let y := (cp (j+1):ℝ)
    let v := fun i => xi e (gamma corr i) (kappa i) a x y
    tau e (gamma corr) (j+1)=a*(if (j+2)%2=0 then maxSix v else max (v 5) (xiSmall e a x y)) :=
  factor_step (tau_positive ep corr j) e _ _ (gamma corr) _


end
end LegendreP2.NestedTau
