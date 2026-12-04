import OppermannP2.Analytic.FrequencyMoments
import OppermannP2.Analytic.HalfTentFourier
import OppermannP2.Analytic.ReciprocalRectangle
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace OppermannP2

open Filter Finset LegendreP2.Bilinear LegendreP2.TentFourier MeasureTheory intervalIntegral
open scoped BigOperators Topology

noncomputable section

/-- The finite peak-one divisor discrepancy on the half tent at left endpoint `A`. -/
def halfTentDivisorDiscrepancy (n A d : ℕ) : ℝ :=
  (∑ m ∈ Ioo A (A + 2 * halfRadius n), if d ∣ m then halfTent n A m else 0) -
    (halfRadius n : ℝ) / d

/-- The weighted divisor discrepancy on the product of two finite axes. -/
def halfTentRectangle (n A : ℕ) (P D : Finset ℕ) (w c : ℕ → ℝ) : ℝ :=
  ∑ p ∈ P, ∑ d ∈ D, w p * c d * halfTentDivisorDiscrepancy n A (p * d)

-- The separated rectangle modes adapt the finite-sum and integral arguments
-- of DyadicTentRectangle.lean and DyadicFrequencyBalance.lean in the frozen
-- Legendre project. The actual window and radius are supplied independently.
def rectPhase (P D : Finset ℕ) (a b : ℕ→ℂ) (k : ℤ) (x : ℝ) : ℂ :=
  ∑p∈P,∑d∈D,a p*b d*phase (k*(x/(p*d:ℕ)))

def rectMode (P D : Finset ℕ) (a b : ℕ→ℂ) (n : ℕ) (c : ℝ) (k : ℤ) : ℂ :=
  ∑p∈P,∑d∈D,a p*b d*halfTentHighMode n (p*d) c k


theorem modes_sum {n A : ℕ} (hn : 2 ≤ n) (P D : Finset ℕ) (w c : ℕ → ℝ)
    (pp : ∀ p ∈ P, 0 < p) (dd : ∀ d ∈ D, 0 < d) :
    HasSum (rectMode P D (fun p => (w p : ℂ)) (fun d => (c d : ℂ))
      (halfRadius n) ((A : ℝ) + halfRadius n)) (halfTentRectangle n A P D w c : ℂ) := by
  unfold rectMode halfTentRectangle
  push_cast
  apply hasSum_sum
  intro p hp
  apply hasSum_sum
  intro d hd
  exact (halfTent_discrepancy_series hn (Nat.mul_pos (pp p hp) (dd d hd))).mul_left ((w p : ℂ) * c d)

private theorem high_separated {M L : ℝ} (hM : M≠0) (hL : L≠0)
    (P D : Finset ℕ) (a b : ℕ→ℂ) (n : ℕ) (x : ℝ) (k : ℤ) :
    let F:=rectPhase P D (fun p=>a p*(p:ℂ)/(2*M)) (fun d=>b d*(d:ℂ)/(2*L)) k
    rectMode P D a b n x k=(M*L/((Real.pi:ℂ)^2*(k:ℂ)^2*n))*(2*F x-F (x+n)-F (x-n)) := by
  dsimp only
  unfold rectMode rectPhase halfTentHighMode
  simp only [mul_sum,←sum_sub_distrib,mul_sub]
  apply sum_congr rfl
  intro p _
  apply sum_congr rfl
  intro d _
  push_cast
  have m0:=Complex.ofReal_ne_zero.mpr hM
  have l0:=Complex.ofReal_ne_zero.mpr hL
  field_simp
  norm_num

theorem high_mode_bound {n : ℕ} (P D : Finset ℕ) (a b : ℕ→ℂ) {k : ℤ} {M L x U : ℝ}
    (mpos : 0<M) (lpos : 0<L)
    (estimate : ∀t∈Set.Icc (x-n) (x+n),
      ‖rectPhase P D (fun p=>a p*(p:ℂ)/(2*M)) (fun d=>b d*(d:ℂ)/(2*L)) k t‖≤U) :
    ‖rectMode P D a b n x k‖≤4*M*L/(Real.pi^2*(k:ℝ)^2*n)*U := by
  let f:=rectPhase P D (fun p=>a p*(p:ℂ)/(2*M)) (fun d=>b d*(d:ℂ)/(2*L)) k
  have mid := estimate x ⟨by linarith [Nat.cast_nonneg (α:=ℝ) n],by linarith [Nat.cast_nonneg (α:=ℝ) n]⟩
  have order : x-(n:ℝ)≤x+n := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  have plus:=estimate (x+n) ⟨order,le_rfl⟩
  have minus:=estimate (x-n) ⟨le_rfl,order⟩
  change ‖f _‖≤U at mid plus minus
  have bound : ‖2*f x-f (x+n)-f (x-n)‖≤4*U := by
    have step:=norm_sub_le (2*f x) (f (x+n))
    simp only [norm_mul,Complex.norm_ofNat] at step
    linarith only [step,norm_sub_le (2*f x-f (x+n)) (f (x-n)),mid,plus,minus]
  rw [high_separated mpos.ne' lpos.ne',norm_mul]
  apply (mul_le_mul_of_nonneg_left bound (norm_nonneg _)).trans_eq
  simp only [norm_div,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos mpos,abs_of_pos lpos,abs_of_pos Real.pi_pos,Complex.norm_intCast,
    Complex.norm_natCast,sq_abs]
  ring

private def avg (f : ℝ→ℝ→ℂ) := ∫ s in (0:ℝ)..1,∫t in (0:ℝ)..1,f s t

private theorem avg_sum {ι : Type*} (s : Finset ι) (f : ι→ℝ→ℝ→ℂ)
    (cont : ∀i∈s,Continuous (f i).uncurry) :
    avg (fun x y=>∑i∈s,f i x y)=∑i∈s,avg (f i) := by
  unfold avg
  have inner (x : ℝ) (i : ι) (hi : i∈s) : Continuous (f i x) :=
    (cont i hi).comp (continuous_const.prodMk continuous_id)
  simp_rw [intervalIntegral.integral_finsetSum (fun i hi=>(inner _ i hi).intervalIntegrable ..)]
  exact intervalIntegral.integral_finsetSum (fun i hi=>(continuous_parametric_intervalIntegral_of_continuous' (cont i hi) 0 1).intervalIntegrable ..)

private theorem avg_mul (v : ℂ) (f : ℝ→ℝ→ℂ) :
    avg (fun x y=>v*f x y)=v*avg f := by simp [avg,intervalIntegral.integral_const_mul]

private theorem avg_norm {U : ℝ} {f : ℝ→ℝ→ℂ}
    (hf : ∀s∈Set.Icc (0:ℝ) 1,∀t∈Set.Icc (0:ℝ) 1,‖f s t‖≤U) : ‖avg f‖≤U := by
  have one {g : ℝ→ℂ} (h : ∀s∈Set.Icc (0:ℝ) 1,‖g s‖≤U) :
      ‖∫s in (0:ℝ)..1,g s‖≤U := by
    have b:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=1) (C:=U) (f:=g) (fun s hs => h s (by
      rw [Set.uIoc_of_le zero_le_one] at hs;exact ⟨hs.1.le,hs.2⟩))
    simpa using b
  exact one (fun s hs=>one (hf s hs))

private theorem low_separated {M L : ℝ} (hM : M≠0) (hL : L≠0)
    {n : ℕ} (hn : 0<n) (P D : Finset ℕ) (a b : ℕ→ℂ)
    (pp : ∀p∈P,0<p) (dd : ∀d∈D,0<d) (x : ℝ) {k : ℤ} (hk : k≠0) :
    let F:=rectPhase P D (fun p=>a p*M/p) (fun d=>b d*L/d) k
    rectMode P D a b n x k=(n:ℂ)/(M*L)*avg (fun s t=>F (x+n*(s-t))) := by
  let c:=fun (p d : ℕ) => a p*M/p*(b d*L/d)
  let f:=fun (p d : ℕ) (s t : ℝ)=>c p d*phase (k*((x+n*(s-t))/(p*d:ℕ)))
  have cf (p d : ℕ) : Continuous (f p d).uncurry := by unfold f Function.uncurry phase;fun_prop
  have es : avg (fun s t=>∑p∈P,∑d∈D,f p d s t)=∑p∈P,∑d∈D,avg (f p d) := by
    rw [avg_sum P (fun p s t=>∑d∈D,f p d s t) (fun p _=>continuous_finsetSum D (fun d _=>cf p d))]
    apply sum_congr rfl
    intro p _
    exact avg_sum D (f p) (fun d _=>cf p d)
  change rectMode P D a b n x k=(n:ℂ)/(M*L)*avg (fun s t=>∑p∈P,∑d∈D,f p d s t)
  rw [es]
  simp only [rectMode,mul_sum]
  apply sum_congr rfl
  intro p hp;apply sum_congr rfl
  intro d hd
  rw [←halfTent_low_eq_high hn (Nat.mul_pos (pp p hp) (dd d hd)) _ hk]
  unfold f halfTentLowMode
  rw [avg_mul]
  unfold avg c
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hM,Complex.ofReal_ne_zero.mpr hL]

theorem low_mode_bound {n : ℕ} (hn : 0<n) (P D : Finset ℕ) (a b : ℕ→ℂ)
    (pp : ∀p∈P,0<p) (dd : ∀d∈D,0<d) {k : ℤ} (hk : k≠0) {M L x U : ℝ}
    (mpos : 0<M) (lpos : 0<L)
    (estimate : ∀t∈Set.Icc (x-n) (x+n),
      ‖rectPhase P D (fun p=>a p*M/p) (fun d=>b d*L/d) k t‖≤U) :
    ‖rectMode P D a b n x k‖≤(n:ℝ)/(M*L)*U := by
  rw [low_separated mpos.ne' lpos.ne' hn P D a b pp dd x hk,norm_mul]
  have pos : 0≤(n:ℝ) := Nat.cast_nonneg _
  simp only [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos mpos,abs_of_pos lpos,Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply avg_norm
  intro s hs t ht
  apply estimate
  constructor
  · nlinarith only [mul_nonneg pos (sub_nonneg.mpr ht.2),mul_nonneg pos hs.1]
  · nlinarith only [mul_nonneg pos (sub_nonneg.mpr hs.2),mul_nonneg pos ht.1]

theorem signed_sum_le {f : ℤ→ℂ} {v : ℂ} (series : HasSum f v) (zero : f 0=0)
    (weight : ℕ→ℝ) {cap : ℝ} (budget : ∀N, (∑k∈range N,weight k)≤cap)
    (cell : ∀k : ℕ,‖f (k+1:ℕ)‖+‖f (-(k+1:ℕ):ℤ)‖≤weight k) : ‖v‖≤cap := by
  let g:=fun k : ℕ=>f k+f (-(k:ℤ))
  have h : HasSum g v := by simpa [g,zero] using series.nat_add_neg
  have shifted : HasSum (fun k : ℕ=>g (k+1)) v := by
    simpa [g,zero] using (hasSum_nat_add_iff' (f:=g) 1).mpr h
  apply le_of_tendsto shifted.tendsto_sum_nat.norm
  apply Eventually.of_forall
  intro N
  apply (norm_sum_le _ _).trans
  apply le_trans _ (budget N)
  exact sum_le_sum (fun k _=>(norm_add_le _ _).trans (cell k))

theorem combine_modes {v u n M L k : ℝ} (hp : 0<n) (m : 0<M) (l : 0<L) (kk : k≠0)
    (u0 : 0≤u) (low : v≤n/(M*L)*u) (high : v≤4*M*L/(Real.pi^2*k^2*n)*u) :
    v≤omega (M*L/n) k*u/2 := by
  have eq : omega (M*L/n) k/2=min (n/(M*L)) (4*M*L/(Real.pi^2*k^2*n)) := by
    unfold omega
    rw [show 2/(M*L/n)*min 1 (((2/Real.pi)*(M*L/n)/k)^2)/2 =
      (n/(M*L))*min 1 (((2/Real.pi)*(M*L/n)/k)^2) by field_simp]
    rw [mul_min_of_nonneg _ _ (by positivity : 0≤n/(M*L)),mul_one]
    congr 1
    field_simp;ring
  rw [show omega (M*L/n) k*u/2=(omega (M*L/n) k/2)*u by ring,eq,
    min_mul_of_nonneg _ _ u0]
  exact le_min low high

theorem unitCoeffs (u : ℕ→ℝ) (T : Finset ℕ) {N : ℝ} (np : 0<N)
    (axis : ∀p∈T,N≤p ∧ (p:ℝ)≤2*N) (bound : ∀p∈T,|u p|≤1) :
    (∀p∈T,‖(u p:ℂ)*N/p‖≤1) ∧ (∀p∈T,‖(u p:ℂ)*(p:ℂ)/(2*N)‖≤1) := by
  constructor <;> intro p hp
  · rw [norm_div,norm_mul,Complex.norm_natCast,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos np,div_le_one (np.trans_le (axis p hp).1)]
    exact (mul_le_of_le_one_left np.le (bound p hp)).trans (axis p hp).1
  · simp only [norm_div,norm_mul,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,
      Complex.norm_ofNat,abs_of_pos np]
    rw [div_le_one (by positivity)]
    exact (mul_le_of_le_one_left (Nat.cast_nonneg p) (bound p hp)).trans (axis p hp).2

/-- The half-radius fully expanded rectangle bound (D6). The first axis
has density `σ` and the second, fully differenced axis has density `ρ`.
The bound applies to either Oppermann half-interval and either choice of axes. -/
theorem halfTent_rectangle_D6 {n A M N : ℕ} (hn : 1999 ≤ n)
    (hA : A = n ^ 2 ∨ A = n * (n + 1)) (hm : 0 < M) (hn' : 0 < N)
    (P D : Finset ℕ) (w c : ℕ → ℝ)
    (pbox : P ⊆ Ico M (2 * M)) (dbox : D ⊆ Ico N (2 * N))
    (pw : ∀ p ∈ P, |w p| ≤ 1) (dw : ∀ d ∈ D, |c d| ≤ 1)
    {ρ σ : ℝ} (rho : 0 ≤ ρ) (sigma : 0 ≤ σ)
    (pcount : (P.card : ℝ) ≤ σ * M) (dcount : (D.card : ℝ) ≤ ρ * N) :
    let S := Real.sqrt ((n : ℝ) ^ 2 + 2 * n)
    |halfTentRectangle n A P D w c| ≤
      Real.sqrt (ρ * σ) *
        (2.55 * (N : ℝ) * M / Real.sqrt N +
          6.60 * Real.sqrt ρ * N * Real.sqrt M * Real.sqrt (Real.sqrt S) +
          27.82 * ρ ^ (1 / 4 : ℝ) * N * M / Real.sqrt (Real.sqrt S)) := by
  classical
  intro S
  let r := halfRadius n
  let center := (A : ℝ) + r
  let phaseWindow := Set.Icc (A : ℝ) ((A : ℝ) + 2 * r)
  let aspect := (M : ℝ) * N / r
  let density := Real.sqrt (ρ * σ)
  let a := density * ((N : ℝ) * M / Real.sqrt N)
  let b := density * (Real.sqrt ρ * N * Real.sqrt M)
  let cc := density * (ρ ^ (1 / 4 : ℝ) * N * M)
  let F := fun i : ℕ => fun x : ℝ => (((i + 1 : ℕ) : ℝ) / aspect) * (x / (r : ℝ))
  let major := fun i : ℕ => fun x : ℝ =>
    a + 2 * b * Real.sqrt (Real.sqrt (F i x)) +
      Real.sqrt (512 / 9 : ℝ) * cc / Real.sqrt (Real.sqrt (F i x))
  let f := rectMode P D (fun p => (w p : ℂ)) (fun d => (c d : ℂ)) r center
  have htwo : 2 ≤ n := by omega
  have hr : 0 < r := by dsimp [r, halfRadius]; omega
  have hrR : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hmR : (0 : ℝ) < M := Nat.cast_pos.mpr hm
  have hnR : (0 : ℝ) < N := Nat.cast_pos.mpr hn'
  have aspect_pos : 0 < aspect := div_pos (mul_pos hmR hnR) hrR
  have an : 0 ≤ a := by dsimp [a, density]; positivity
  have bn : 0 ≤ b := by dsimp [b, density]; positivity
  have cn : 0 ≤ cc := by dsimp [cc, density]; positivity
  have window_eq : Set.Icc (center - (r : ℝ)) (center + (r : ℝ)) = phaseWindow := by
    rw [show center - (r : ℝ) = A by dsimp [center]; ring,
      show center + (r : ℝ) = (A : ℝ) + 2 * r by dsimp [center]; ring]
  have x_pos {x : ℝ} (hx : x ∈ phaseWindow) : 0 < x := by
    have na : 0 < A := by rcases hA with rfl | rfl <;> positivity
    exact (Nat.cast_pos.mpr na).trans_le hx.1
  have F_pos (i : ℕ) {x : ℝ} (hx : x ∈ phaseWindow) : 0 < F i x := by
    dsimp [F]
    exact mul_pos (div_pos (by positivity) aspect_pos) (div_pos (x_pos hx) hrR)
  have major_nonneg (i : ℕ) (x : ℝ) : 0 ≤ major i x := by dsimp [major]; positivity
  have major_cont (i : ℕ) : ContinuousOn (major i) phaseWindow := by
    have freq : Continuous (F i) := by
      dsimp [F]
      fun_prop
    have q := Real.continuous_sqrt.comp (Real.continuous_sqrt.comp freq)
    have q_ne x (hx : x ∈ phaseWindow) : Real.sqrt (Real.sqrt (F i x)) ≠ 0 :=
      (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (F_pos i hx))).ne'
    exact (continuousOn_const.add (continuousOn_const.mul q.continuousOn)).add
      (continuousOn_const.div q.continuousOn q_ne)
  have choose_max (i : ℕ) : ∃ x ∈ phaseWindow, IsMaxOn (major i) phaseWindow x := by
    apply isCompact_Icc.exists_isMaxOn ?_ (major_cont i)
    exact ⟨(A : ℝ), le_rfl, by have h : (0 : ℝ) ≤ r := hrR.le; linarith⟩
  choose x hx hmax using choose_max
  have pp (p : ℕ) (hp : p ∈ P) : 0 < p := hm.trans_le (mem_Ico.mp (pbox hp)).1
  have dd (d : ℕ) (hd : d ∈ D) : 0 < d := hn'.trans_le (mem_Ico.mp (dbox hd)).1
  have axis (Q : Finset ℕ) (K : ℕ) (h : Q ⊆ Ico K (2 * K)) (q : ℕ) (hq : q ∈ Q) :
      (K : ℝ) ≤ q ∧ (q : ℝ) ≤ 2 * K := by
    obtain ⟨hlo, hhi⟩ := mem_Ico.mp (h hq)
    exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi.le⟩
  have wp := unitCoeffs w P hmR (axis P M pbox) pw
  have wd := unitCoeffs c D hnR (axis D N dbox) dw
  have point (i : ℕ) {k : ℤ} (hk : k ≠ 0) (habs : |(k : ℝ)| = ((i + 1 : ℕ) : ℝ))
      {y : ℝ} (hy : y ∈ phaseWindow)
      (u v : ℕ → ℂ) (pu : ∀ p ∈ P, ‖u p‖ ≤ 1) (dv : ∀ d ∈ D, ‖v d‖ ≤ 1) :
      ‖rectPhase P D u v k y‖ ≤ major i (x i) := by
    have nonzero : (k : ℝ) * y ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.mpr hk) (x_pos hy).ne'
    have mode := dyadic_reciprocal_rectangle_bound hm hn' P D pbox dbox u v pu dv nonzero
      rho sigma pcount dcount
    have eq_phase : rectPhase P D u v k y =
        ∑ p ∈ P, u p * ∑ d ∈ D, shortRow ((k : ℝ) * y) v p d := by
      unfold rectPhase
      apply sum_congr rfl
      intro p _
      rw [mul_sum]
      apply sum_congr rfl
      intro d _
      simp only [shortRow, Nat.cast_mul, mul_div_assoc, mul_assoc]
    have eq_freq : |(k : ℝ) * y| / ((M : ℝ) * N) = F i y := by
      rw [abs_mul, abs_of_pos (x_pos hy), habs]
      dsimp [F, aspect]
      field_simp
    dsimp only at mode
    rw [← eq_phase, eq_freq, ← LegendreP2.TruncatedDifference.sqrt_sqrt_quarter (F_pos i hy).le] at mode
    exact (mode.trans_eq (show _ = major i y by dsimp [major, a, b, cc, density]; ring)).trans
      (hmax i hy)
  have single (i : ℕ) {k : ℤ} (hk : k ≠ 0) (habs : |(k : ℝ)| = ((i + 1 : ℕ) : ℝ)) :
      ‖f k‖ ≤ omega aspect (i + 1 : ℕ) * major i (x i) / 2 := by
    rw [← habs]
    apply combine_modes hrR hmR hnR (abs_ne_zero.mpr (Int.cast_ne_zero.mpr hk))
      (major_nonneg i (x i))
    · apply low_mode_bound hr P D _ _ pp dd hk hmR hnR
      intro y hy
      exact point i hk habs (window_eq ▸ hy) _ _ wp.1 wd.1
    · rw [sq_abs]
      apply high_mode_bound P D _ _ hmR hnR
      intro y hy
      exact point i hk habs (window_eq ▸ hy) _ _ wp.2 wd.2
  have zero : f 0 = 0 := by simp [f, rectMode, halfTentHighMode]
  have cells (i : ℕ) :
      ‖f (i + 1 : ℕ)‖ + ‖f (-(i + 1 : ℕ) : ℤ)‖ ≤ omega aspect (i + 1 : ℕ) * major i (x i) := by
    have pos := single i (k := (i + 1 : ℕ)) (by positivity) (by
      simp only [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (i + 1))])
    have neg := single i (k := (-(i + 1 : ℕ) : ℤ)) (by push_cast; omega) (by
      simp only [Int.cast_neg, Int.cast_natCast, abs_neg,
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (i + 1))])
    linarith only [pos, neg]
  have budgets (i : ℕ) : (∑ k ∈ range i, omega aspect (k + 1 : ℕ) * major k (x k)) ≤
      2.55 * a + 6.60 * b * Real.sqrt (Real.sqrt S) +
        27.82 * cc / Real.sqrt (Real.sqrt S) :=
    halfRadius_frequency_budget hn hA aspect_pos an bn cn (range i) x
      (fun k _ => (hx k).1) (fun k _ => (hx k).2)
  have final := signed_sum_le (modes_sum (A := A) htwo P D w c pp dd) zero _ budgets cells
  rw [Complex.norm_real, Real.norm_eq_abs] at final
  exact final.trans_eq (by dsimp [a, b, cc, density]; ring)

end

end OppermannP2
