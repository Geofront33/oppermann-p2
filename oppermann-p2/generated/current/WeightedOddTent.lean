import WeightedOddBlock
import FrequencyLogGeometric
import Batteries.Tactic.OpenPrivate

namespace OppermannP2.WeightedOddTent

open Finset Real LegendreP2 LegendreP2.Bilinear
open MonotoneGateBlockFourierAudit
open ScoreSieveFrequencyRectangleExperiment (signed signed_pos signed_neg signed_natAbs oddWeight
  oddWeight_unit frequencyPrice)
open ScoreSieveBlockFourierExperiment (axisSquare frequencySquare)
open ScoreSieveDyadicFrequencyExperiment (geometric_budget)
open WeightedOddBlock (logPrice diagonalBase offCoeff offCoeff_nonneg block_test)
open ImprovedFrequencyBlockPowers (powers rates)
open FrequencyLogGeometric (tailRatio scaled_signed_tail)
open ScoreSieveFrequencyCutoffExperiment (fee emptyLowFee cutoff_fee empty_low_fee)
open ScoreSievePrefixFrequencyFeesExperiment (high_half high_fiveQuarters low_half low_fiveQuarters)
open private axisSquare_unit frequencySquare_unit from OppermannP2.Analytic.HeadTail.ScoreSieveFrequencyRectangleExperiment
open private scaled_rpow from OppermannP2.Analytic.HeadTail.ScoreSieveFrequencyTailExperiment
open private frequencyGap from OppermannP2.Analytic.HeadTail.ScoreSieveFrequencyCutoffExperiment
open private doubleQ from OppermannP2.Analytic.HeadTail.ScoreSievePrefixFourierKernelExperiment

noncomputable section

def cutoffRoot (N H : ℝ) : ℝ := sqrt (3.8+0.481*min (log N) (log H+0.4))

/-- The exact Fourier root becomes a function of the occupied box area
once the physical radius is at least 0.4949 times the reference root. -/
theorem cutoff_root_of_area {N Q J V : ℝ} (Q0 : 0 ≤ Q)
    (modulus : log N ≤ J) (area : Q ≤ exp V/0.4949) :
    cutoffRoot N (1+5*Q) ≤ sqrt (3.8+0.481*min J (2.81+max 0 V)) := by
  have majorant : (1+5/(0.4949:ℝ)) ≤ exp 2.41 := by
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (show 0 ≤ (2.41:ℝ) by norm_num) 9)
    norm_num [sum_range_succ,Nat.factorial]
  have boundary : log (1+5/(0.4949:ℝ)) ≤ 2.41 := by
    rw [←log_exp (2.41:ℝ)]
    exact log_le_log (by norm_num) majorant
  have e1 : 1 ≤ exp (max 0 V) := by
    rw [←exp_zero]
    exact exp_le_exp.mpr (le_max_left _ _)
  have scaled := area.trans (div_le_div_of_nonneg_right (exp_le_exp.mpr (le_max_right 0 V))
    (by norm_num : (0:ℝ) ≤ 0.4949))
  have initial : 1+5*Q ≤ (1+5/0.4949)*exp (max 0 V) := by
    exact (add_le_add e1 (mul_le_mul_of_nonneg_left scaled (by norm_num : (0:ℝ) ≤ 5))).trans_eq (by ring)
  have logs := log_le_log (show 0 < 1+5*Q by positivity) initial
  rw [log_mul (by norm_num) (exp_pos _).ne',log_exp] at logs
  have cap : log (1+5*Q)+0.4 ≤ 2.81+max 0 V := by linarith only [logs,boundary]
  unfold cutoffRoot
  exact sqrt_le_sqrt (add_le_add_right (mul_le_mul_of_nonneg_left (min_le_min modulus cap)
    (by norm_num : (0:ℝ) ≤ 0.481)) _)

def coefficient (P N : ℕ) (X E rho H s : ℝ) : ℝ :=
  offCoeff (2*P) N X E rho s +
    if s=1/2 then diagonalBase P N E*cutoffRoot N H else 0

theorem coefficient_nonneg (P N : ℕ) {X E rho H s : ℝ} (rho0 : 0 ≤ rho) :
    0 ≤ coefficient P N X E rho H s := by
  unfold coefficient cutoffRoot diagonalBase
  exact add_nonneg (offCoeff_nonneg (2*P) N X E rho rho0 s) (by split_ifs <;> positivity)

theorem coefficient_price (P N : ℕ) (X E rho H k : ℝ) :
    frequencyPrice powers (coefficient P N X E rho H) k =
      (diagonalBase P N E*cutoffRoot N H)*k^(1/2:ℝ) +
        frequencyPrice powers (offCoeff (2*P) N X E rho) k := by
  unfold coefficient frequencyPrice powers
  rw [sum_insert (by norm_num),sum_insert (by norm_num),sum_singleton]
  norm_num
  ring

/-- The original triangular tent, with the weighted diagonal and with
the positive and inverse powers priced exactly as in the old kernel. -/
theorem rectangle_bound_at_cutoff {width center fold H P N : ℕ} {X E rho : ℝ}
    (widthTwo : 2 ≤ width) (fp : 0 < fold) (hp : 0 < H) (pp : 0 < P)
    (size : 16 ≤ N) (even : Even N) (xp : 0 < X)
    (I J : Finset ℕ) (a b : ℕ → ℂ) (stop : ℕ → ℕ)
    (long : I ⊆ Ico (2*P) (4*P)) (odd : ∀ m ∈ I, Odd m)
    (short : ∀ d ∈ J, N ≤ d ∧ d < 2*N ∧ Odd d)
    (recip : (∑ m ∈ I,1/(m:ℝ)^2) ≤ E) (density : (J.card:ℝ) ≤ rho*N) (rho0 : 0 ≤ rho)
    (au : ∀ m ∈ I,‖a m‖ ≤ 1) (bu : ∀ n ∈ J,‖b n‖ ≤ 1)
    (fits : ∀ m ∈ I,∀ n ∈ J,0 < fold*(m*n) ∧ Odd (fold*(m*n)) ∧ fold*(m*n) ≤ center)
    (tl : X/2 ≤ (center:ℝ)/(2*fold)) (tu : ((center:ℝ)+2*halfRadius width)/(2*fold) ≤ X) :
    let r := (halfRadius width:ℝ)/((2*fold:ℕ):ℝ)
    let M := (2*P:ℕ)
    ‖rectangle width center fold I J a b stop‖ ≤
      2*r*frequencyPrice powers (coefficient P N X E rho H) (H-1:ℕ) +
      (32*r/π^2)*∑ s∈powers, coefficient P N X E rho H s*
        (((M:ℝ)*N/r)^2*(H:ℝ)^s/(H:ℝ)^2)/(1-(2:ℝ)^(s-2)) := by
  let R := halfRadius width
  let scale := 2*fold
  let c : ℝ := (center:ℝ)+R
  let r : ℝ := (R:ℝ)/scale
  let M : ℕ := 2*P
  let B := offCoeff M N X E rho
  let D := diagonalBase P N E
  let F := coefficient P N X E rho H
  intro r' M'
  change _ ≤ 2*r*frequencyPrice powers F (H-1:ℕ) +
    (32*r/π^2)*∑ s∈powers,F s*(((M:ℝ)*N/r)^2*(H:ℝ)^s/(H:ℝ)^2)/(1-(2:ℝ)^(s-2))
  have rp : 0 < R := by unfold R halfRadius; omega
  have sp : 0 < scale := by unfold scale; omega
  have sP : (0:ℝ)<scale := by exact_mod_cast sp
  have rP : 0 < r := by unfold r; positivity
  have mp : (0:ℝ) < M := by unfold M; positivity
  have np : 0 < N := by omega
  have nP : (0:ℝ) < N := by exact_mod_cast np
  have hP : (0:ℝ) < H := by exact_mod_cast hp
  have E0 : 0 ≤ E := (sum_nonneg (fun _ _ => by positivity)).trans recip
  have ap (m) (hm : m ∈ I) : 0 < m := (show 0 < M by unfold M; omega).trans_le (mem_Ico.mp (long hm)).1
  have bp (n) (hn : n ∈ J) : 0 < n := np.trans_le (short n hn).1
  have mU (m) (hm : m∈I) : (m:ℝ)≤2*M := by
    exact_mod_cast (show m ≤ 2*M by have h := (mem_Ico.mp (long hm)).2; unfold M; omega)
  have nU (n) (hn : n∈J) : (n:ℝ)≤2*N := by exact_mod_cast (short n hn).2.1.le
  let f (k : ℤ) := oddWeight k * scaledMode scale R I J a b stop c k
  have series := rectangle_series widthTwo I J a b stop fits
  change HasSum f _ at series
  have zero : f 0=0 := by simp [f,scaledMode,halfTentHighMode]
  have range_ok (t : ℝ) (ht : t ∈ Set.Icc (c-R) (c+R)) : t/scale ∈ Set.Icc (X/2) X := by
    have t₀ : (center:ℝ) ≤ t := by dsimp [c] at ht; linarith only [ht.1]
    have t₁ : t ≤ (center:ℝ)+2*R := by dsimp [c] at ht; linarith only [ht.2]
    have lo := div_le_div_of_nonneg_right t₀ sP.le
    have hi := div_le_div_of_nonneg_right t₁ sP.le
    exact ⟨(by simpa [scale,Nat.cast_mul] using tl.trans (by simpa [scale,Nat.cast_mul] using lo)),
      (by simpa [scale,Nat.cast_mul] using hi.trans (by simpa [scale,Nat.cast_mul,R] using tu))⟩
  have mode_reindex (U : Finset ℕ) (neg : Bool) :
      (∑ k∈U,f (signed neg k)) = blockMode scale R I J (U.map (signed neg)) a b stop oddWeight c := by
    rw [blockMode,sum_map]
  have none_zero (U : Finset ℕ) (pos : ∀ k ∈ U, 0 < k) (neg : Bool) :
      ∀ k∈U.map (signed neg),k≠0 := by
    intro k hk hz
    obtain ⟨u,hu,eq⟩ := mem_map.mp hk
    have p := pos u hu
    have z := congrArg Int.natAbs (eq.trans hz)
    simp at z
    omega
  have test := block_test pp size even xp I J stop long odd recip short density rho0
  have low_sign (neg : Bool) : ‖∑ k∈Ico 1 H,f (signed neg k)‖ ≤ r*frequencyPrice powers F (H-1:ℕ) := by
    by_cases hh : H=1
    · have rzero : frequencyPrice powers F 0 = 0 := by
        unfold frequencyPrice
        exact sum_eq_zero fun s hs => by rw [zero_rpow (ne_of_gt (rates s hs).1),mul_zero]
      simp [hh,rzero]
    let K := H-1
    have kp : 0 < K := by unfold K; omega
    have kP : (0:ℝ) < K := by exact_mod_cast kp
    have kH : (K:ℝ) ≤ H := by exact_mod_cast (Nat.sub_le H 1)
    have support : ∀ k∈Ico 1 H,0<k ∧ k<2*K := by
      intro k hk
      have h := mem_Ico.mp hk
      unfold K
      omega
    have card : (Ico 1 H).card ≤ K := by simp [K,Nat.card_Ico]
    rw [mode_reindex]
    apply low_block_bound sp rp I J _ a b stop oddWeight ap bp
      (none_zero _ (fun k hk=>(support k hk).1) neg) c
    intro t ht
    have h := test K kp _ support card neg a b oddWeight au bu
      (fun k _=>(oddWeight_unit k).le) _ (range_ok t ht)
    rw [show (H-1:ℕ)=K by rfl]
    rw [coefficient_price]
    have root : sqrt (logPrice N K) ≤ cutoffRoot N H := by
      unfold cutoffRoot logPrice
      apply sqrt_le_sqrt
      have logs := min_le_min (le_refl (log (N:ℝ))) (show log (K:ℝ) ≤ log (H:ℝ)+0.4 from by
        linarith only [log_le_log kP kH])
      exact add_le_add_right (mul_le_mul_of_nonneg_left logs (by norm_num : (0:ℝ) ≤ 0.481)) _
    have bound := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left root (sqrt_nonneg (E*P/(4*(N:ℝ)))))
      (by positivity : 0 ≤ (K:ℝ)^(1/2:ℝ))
    exact h.trans (add_le_add bound le_rfl)
  have low : ‖∑ k∈Ico 1 H,f k‖+‖∑ k∈Ico 1 H,f (-k:ℤ)‖ ≤
      2*r*frequencyPrice powers F (H-1:ℕ) := by
    simpa only [signed_pos,signed_neg,two_mul,add_mul] using add_le_add (low_sign false) (low_sign true)
  let C := 32*(scale:ℝ)*(M:ℝ)^2*(N:ℝ)^2/(π^2*R)
  have C0 : 0 ≤ C := by unfold C; positivity
  let Dweight := C*D*((H:ℝ)^(1/2:ℝ)/(H:ℝ)^2)
  have DW0 : 0 ≤ Dweight := by unfold Dweight D diagonalBase; positivity
  let off (i : ℕ) := C*∑ s∈powers,B s*((H:ℝ)*2^i)^s/((H:ℝ)*2^i)^2
  have high_sign (i : ℕ) (neg : Bool) :
      ‖∑ k∈Ico (H*2^i) (H*2^(i+1)),f (signed neg k)‖ ≤
      (16*(scale:ℝ)*(M:ℝ)^2*(N:ℝ)^2/(π^2*R*((H:ℝ)*2^i)^2))*
        (D*sqrt (logPrice N ((H:ℝ)*2^i))*((H:ℝ)*2^i)^(1/2:ℝ)+
          frequencyPrice powers B ((H:ℝ)*2^i)) := by
    let K := H*2^i
    have kp : 0<K := by unfold K; positivity
    have kP : (0:ℝ)<K := by exact_mod_cast kp
    have range : Ico (H*2^i) (H*2^(i+1)) = Ico K (2*K) := by
      unfold K
      rw [pow_succ]
      congr 1
      ring
    have support : ∀ k∈Ico K (2*K),0<k ∧ k<2*K := by
      intro k hk
      exact ⟨kp.trans_le (mem_Ico.mp hk).1,(mem_Ico.mp hk).2⟩
    have card : (Ico K (2*K)).card≤K := by simp [Nat.card_Ico,two_mul]
    rw [range,mode_reindex]
    have expr : (K:ℝ)=(H:ℝ)*2^i := by unfold K; push_cast; rfl
    rw [←expr]
    apply high_block_bound rp I J _ a b stop oddWeight ap bp
      (none_zero _ (fun k hk=>(support k hk).1) neg) mp nP kP c
    intro t ht
    apply test K kp _ support card neg _ _ _
    · exact fun m hm=>axisSquare_unit mp a m (mU m hm) (au m hm)
    · exact fun n hn=>axisSquare_unit nP b n (nU n hn) (bu n hn)
    · intro k hk
      obtain ⟨u,hu,eq⟩ := mem_map.mp hk
      apply frequencySquare_unit oddWeight k kp _ (oddWeight_unit k).le
      rw [←eq,signed_natAbs]
      exact (mem_Ico.mp hu).1
    · exact range_ok t ht
  have high (i : ℕ) :
      ‖∑ k∈Ico (H*2^i) (H*2^(i+1)),f k‖ + ‖∑ k∈Ico (H*2^i) (H*2^(i+1)),f (-k:ℤ)‖ ≤
        Dweight*(tailRatio^i*sqrt (logPrice N ((H:ℝ)*2^i)))+off i := by
    have h := add_le_add (high_sign i false) (high_sign i true)
    simp only [signed_pos,signed_neg] at h
    refine h.trans_eq ?_
    have pow := scaled_rpow (H:ℝ) hP (1/2:ℝ) i
    have ratio : (2:ℝ)^((1/2:ℝ)-2)=tailRatio := by unfold tailRatio; norm_num
    rw [ratio] at pow
    simp only [frequencyPrice,Dweight,off,←sum_div]
    have collect :
        C*D*((H:ℝ)^(1/2:ℝ)/(H:ℝ)^2)*(tailRatio^i*sqrt (logPrice N ((H:ℝ)*2^i))) =
        C*D*sqrt (logPrice N ((H:ℝ)*2^i))*(((H:ℝ)^(1/2:ℝ)/(H:ℝ)^2)*tailRatio^i) := by ring
    rw [collect,←pow]
    unfold C
    ring
  let offTotal := C*∑ s∈powers,B s*(H:ℝ)^s/(H:ℝ)^2/(1-(2:ℝ)^(s-2))
  have off_sum (j : ℕ) : (∑ i∈range j,off i) ≤ offTotal := by
    have factor (s : ℝ) (i : ℕ) : B s*((H:ℝ)*2^i)^s/((H:ℝ)*2^i)^2 =
        B s*(H:ℝ)^s/(H:ℝ)^2*((2:ℝ)^(s-2))^i := by
      rw [mul_div_assoc,scaled_rpow H hP s i]
      ring
    simp only [off,offTotal,←mul_sum,factor]
    apply mul_le_mul_of_nonneg_left _ C0
    rw [sum_comm]
    apply sum_le_sum
    intro s hs
    apply geometric_budget (by positivity)
    · exact (rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2)
        (show s-2 < 0 by linarith only [(rates s hs).2])).trans_eq (rpow_zero _)
    · exact div_nonneg (mul_nonneg (offCoeff_nonneg M N X E rho rho0 s) (by positivity)) (by positivity)
  have raw := scaled_signed_tail series zero hp np (A:=3.8) (c:=0.481)
    (by norm_num) (by norm_num) DW0 off low (by simpa only [logPrice] using high) off_sum
  refine raw.trans_eq ?_
  have normal : C = 32*r/π^2*(((M:ℝ)*N/r)^2) := by unfold C r; field_simp
  have merge :
      (∑ s∈powers,F s*((H:ℝ)^s)/(H:ℝ)^2/(1-(2:ℝ)^(s-2))) =
      D*cutoffRoot N H*((H:ℝ)^(1/2:ℝ)/(H:ℝ)^2)/(1-tailRatio) +
        ∑ s∈powers,B s*(H:ℝ)^s/(H:ℝ)^2/(1-(2:ℝ)^(s-2)) := by
    unfold powers F coefficient B D
    rw [sum_insert (by norm_num),sum_insert (by norm_num),sum_singleton]
    norm_num
    unfold tailRatio M
    ring
  unfold offTotal Dweight
  change _ + (C*D*((H:ℝ)^(1/2:ℝ)/(H:ℝ)^2) * (cutoffRoot N H/(1-tailRatio)) +
    C*∑ s∈powers,B s*(H:ℝ)^s/(H:ℝ)^2/(1-(2:ℝ)^(s-2))) = _
  have factor :
      (∑ s∈powers,F s*(((M:ℝ)*N/r)^2*(H:ℝ)^s/(H:ℝ)^2)/(1-(2:ℝ)^(s-2))) =
      ((M:ℝ)*N/r)^2*(∑ s∈powers,F s*(H:ℝ)^s/(H:ℝ)^2/(1-(2:ℝ)^(s-2))) := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [factor,merge,normal]
  ring

private theorem coefficient_mono (P N : ℕ) {X E rho H T s : ℝ}
    (hp : 0 < H) (le : H ≤ T) :
    coefficient P N X E rho H s ≤ coefficient P N X E rho T s := by
  unfold coefficient cutoffRoot
  apply add_le_add le_rfl
  split_ifs
  · apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
    exact sqrt_le_sqrt (add_le_add_right
      (mul_le_mul_of_nonneg_left (min_le_min le_rfl (add_le_add (log_le_log hp le) le_rfl))
        (by norm_num : (0:ℝ) ≤ 0.481)) _)
  · exact le_rfl

/-- Uniform triangular-window estimate, with the small-area cutoff and
the frequency-limited weighted diagonal. The inverse terms retain
their original coefficients and do not inherit the diagonal taper. -/
theorem rectangle_price {width center fold P N : ℕ} {X E rho : ℝ}
    (widthTwo : 2 ≤ width) (fp : 0 < fold) (pp : 0 < P) (size : 16 ≤ N) (even : Even N) (xp : 0 < X)
    (I J : Finset ℕ) (a b : ℕ → ℂ) (stop : ℕ → ℕ)
    (long : I ⊆ Ico (2*P) (4*P)) (odd : ∀ m ∈ I, Odd m)
    (short : ∀ d ∈ J, N ≤ d ∧ d < 2*N ∧ Odd d)
    (recip : (∑ m ∈ I,1/(m:ℝ)^2) ≤ E) (density : (J.card:ℝ) ≤ rho*N) (rho0 : 0 ≤ rho)
    (au : ∀ m ∈ I,‖a m‖ ≤ 1) (bu : ∀ n ∈ J,‖b n‖ ≤ 1)
    (fits : ∀ m ∈ I,∀ n ∈ J,0 < fold*(m*n) ∧ Odd (fold*(m*n)) ∧ fold*(m*n) ≤ center)
    (tl : X/2 ≤ (center:ℝ)/(2*fold)) (tu : ((center:ℝ)+2*halfRadius width)/(2*fold) ≤ X) :
    let r := (halfRadius width:ℝ)/((2*fold:ℕ):ℝ)
    let M := 2*P
    let Q := (M:ℝ)*N/(2*r)
    let D := diagonalBase P N E*cutoffRoot N (1+5*Q)
    let I₁ := sqrt 2*ImprovedFrequencyBlockPowers.inverseBase M N X E rho
    let I₂ := ImprovedFrequencyBlockPowers.threeQuartersPrice M N X E rho
    let Pos := ScoreSieveFrequencyBoxExperiment.positive M N X E rho
    ‖rectangle width center fold I J a b stop‖ ≤ r*(
      6.27*D*Q^(1/2:ℝ)*min 1 (((11/5:ℝ)*Q)^(3/2:ℝ)) +
      6.27*I₁*Q^(1/2:ℝ)+15.2*I₂*Q^(3/4:ℝ)+24.6*Pos*Q^(5/4:ℝ)) := by
  intro r M Q D I₁ I₂ Pos
  have rp : 0 < r := by
    have h : 0 < halfRadius width := by unfold halfRadius; omega
    dsimp [r]
    positivity
  have np : 0 < N := by omega
  have qp : 0 < Q := by dsimp [Q,M]; positivity
  have D0 : 0 ≤ D := by dsimp [D]; unfold diagonalBase cutoffRoot; positivity
  have I10 : 0 ≤ I₁ := by dsimp [I₁]; unfold ImprovedFrequencyBlockPowers.inverseBase; positivity
  have I20 : 0 ≤ I₂ := by dsimp [I₂]; unfold ImprovedFrequencyBlockPowers.threeQuartersPrice ImprovedFrequencyBlockPowers.inverseBase; positivity
  have P0 : 0 ≤ Pos := by dsimp [Pos]; unfold ScoreSieveFrequencyBoxExperiment.positive; positivity
  let A := coefficient P N X E rho (1+5*Q)
  have A0 (s : ℝ) (_ : s ∈ powers) : 0 ≤ A s := coefficient_nonneg P N rho0
  have fa : A (1/2) = D+I₁ := by norm_num [A,coefficient,offCoeff,D,I₁,M]; ring
  have fb : A (3/4) = I₂ := by norm_num [A,coefficient,offCoeff,I₂,M]
  have fc : A (5/4) = Pos := by norm_num [A,coefficient,offCoeff,Pos,M]
  have eqQ : (M:ℝ)*N/r=2*Q := by dsimp [Q]; ring
  have raw (H : ℕ) (hp : 0 < H) (hm : (H:ℝ) ≤ 1+5*Q) :
      ‖rectangle width center fold I J a b stop‖ ≤
      2*r*frequencyPrice powers A (H-1:ℕ) +
        (128*r/π^2)*∑ s∈powers,A s*(Q^2*(H:ℝ)^s/(H:ℝ)^2)/(1-(2:ℝ)^(s-2)) := by
    let B := coefficient P N X E rho H
    have cmp (s : ℝ) : B s ≤ A s := coefficient_mono P N (by exact_mod_cast hp) hm
    have base := rectangle_bound_at_cutoff widthTwo fp hp pp size even xp I J a b stop long odd
      short recip density rho0 au bu fits tl tu
    change _ ≤ 2*r*frequencyPrice powers B (H-1:ℕ) +
      (32*r/π^2)*∑ s∈powers,B s*(((M:ℝ)*N/r)^2*(H:ℝ)^s/(H:ℝ)^2)/(1-(2:ℝ)^(s-2)) at base
    rw [doubleQ _ _ _ _ _ _ eqQ] at base
    refine base.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity))
      (mul_le_mul_of_nonneg_left ?_ (by positivity)))
    · unfold frequencyPrice
      exact sum_le_sum fun s _ => mul_le_mul_of_nonneg_right (cmp s) (by positivity)
    · apply sum_le_sum
      intro s hs
      have sg := frequencyGap (rates s hs).2
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (cmp s) (by positivity)) sg.le
  let H := ⌈5*Q⌉₊
  have hp : 0 < H := Nat.ceil_pos.mpr (by positivity)
  have hH : (H:ℝ) ≤ 1+5*Q := by
    have roof := Nat.ceil_lt_add_one (show 0 ≤ 5*Q by positivity)
    dsimp [H]
    linarith
  have uniform := (raw H hp hH).trans (cutoff_fee qp rp.le powers A A0 rates)
  have small := (raw 1 (by decide) (by push_cast; linarith only [qp])).trans_eq
    (by simpa using (empty_low_fee (Q:=Q) (r:=r) powers A (fun s hs => (rates s hs).1)))
  have uCap : (∑ s∈powers,A s*Q^s*fee s) ≤
      6.27*(D+I₁)*Q^(1/2:ℝ)+15.2*I₂*Q^(3/4:ℝ)+24.6*Pos*Q^(5/4:ℝ) := by
    unfold powers
    rw [sum_insert (by norm_num),sum_insert (by norm_num),sum_singleton,fa,fb,fc]
    have h₁ : fee (1/2) ≤ 6.27 := high_half
    have h₃ : fee (5/4) ≤ 24.6 := high_fiveQuarters
    have one := mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (D+I₁)*Q^(1/2:ℝ))
    have two := mul_le_mul_of_nonneg_left ImprovedFrequencyTent.high_threeQuarters (by positivity : 0 ≤ I₂*Q^(3/4:ℝ))
    have three := mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ Pos*Q^(5/4:ℝ))
    linarith only [one,two,three]
  have sCap : (∑ s∈powers,A s*Q^2*emptyLowFee s) ≤ Q^2*(20.1*(D+I₁)+26*I₂+34*Pos) := by
    unfold powers
    rw [sum_insert (by norm_num),sum_insert (by norm_num),sum_singleton,fa,fb,fc]
    have h₁ : emptyLowFee (1/2) ≤ 20.1 := low_half
    have h₃ : emptyLowFee (5/4) ≤ 34 := low_fiveQuarters
    have one := mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (D+I₁)*Q^2)
    have two := mul_le_mul_of_nonneg_left ImprovedFrequencyTent.low_threeQuarters (by positivity : 0 ≤ I₂*Q^2)
    have three := mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ Pos*Q^2)
    linarith only [one,two,three]
  have best := le_min (uniform.trans (mul_le_mul_of_nonneg_left uCap rp.le))
    (small.trans (mul_le_mul_of_nonneg_left sCap rp.le))
  rw [←mul_min_of_nonneg _ _ rp.le] at best
  refine best.trans (mul_le_mul_of_nonneg_left
    ((ImprovedFrequencyTent.mixed_price (add_nonneg D0 I10) I20 P0 qp).trans ?_) rp.le)
  have gain : 6.27*I₁*Q^(1/2:ℝ)*min 1 (((11/5:ℝ)*Q)^(3/2:ℝ)) ≤ 6.27*I₁*Q^(1/2:ℝ) := by
    simpa using mul_le_mul_of_nonneg_left (min_le_left 1 (((11/5:ℝ)*Q)^(3/2:ℝ)))
      (by positivity : 0 ≤ 6.27*I₁*Q^(1/2:ℝ))
  linarith only [gain]

#print axioms rectangle_bound_at_cutoff
#print axioms rectangle_price
#print axioms cutoff_root_of_area

end
end OppermannP2.WeightedOddTent
