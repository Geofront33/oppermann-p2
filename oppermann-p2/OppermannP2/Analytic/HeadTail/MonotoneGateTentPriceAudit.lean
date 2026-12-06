import OppermannP2.Analytic.HeadTail.MonotoneGateBlockTestAudit
import OppermannP2.Analytic.HeadTail.ScoreSievePrefixFourierKernelExperiment
import Batteries.Tactic.OpenPrivate

/-! An odd tent with arbitrary short-dependent long cutoffs has the
same uniform and small-area power prices as a separable rectangle. -/

namespace OppermannP2.MonotoneGateTentPriceAudit

open Finset Real LegendreP2.Bilinear
open MonotoneGateBlockFourierAudit MonotoneGateBlockTestAudit
open ScoreSieveFrequencyRectangleExperiment (signed signed_pos signed_neg signed_natAbs
  oddWeight oddWeight_unit frequencyPrice)
open ScoreSieveBlockFourierExperiment (axisSquare frequencySquare)
open ScoreSieveFrequencyTailExperiment
open ScoreSieveFrequencyCutoffExperiment
open ScoreSieveFrequencyBoxExperiment (powers coeff)
open ScoreSievePrefixFourierKernelExperiment (uniformPrice smallPrice)
open private axisSquare_unit frequencySquare_unit from OppermannP2.Analytic.HeadTail.ScoreSieveFrequencyRectangleExperiment
open private rates positivity_coeff fee_normalize low_fee_normalize doubleQ
  from OppermannP2.Analytic.HeadTail.ScoreSievePrefixFourierKernelExperiment

noncomputable section

/-- Raw signed Fourier bound with an integer cutoff. Turning `H` into
`ceil(5Q)` gives a uniform price, while `H=1` gives the useful small-Q
diagonal price with exactly zero low contribution. -/
theorem rectangle_bound_at_cutoff {width center fold H : ℕ} (widthTwo : 2 ≤ width) (fp : 0 < fold)
    (hp : 0 < H) (P : Finset ℝ) (A : ℝ→ℝ)
    (A0 : ∀ s∈P,0≤A s) (rates : ∀ s∈P,0<s ∧ s<2)
    (I J : Finset ℕ) (a b : ℕ→ℂ) (stop : ℕ → ℕ) (ap : ∀ m ∈ I, 0 < m) (bp : ∀ n ∈ J, 0 < n)
    (au : ∀ m∈I,‖a m‖≤1) (bu : ∀ n∈J,‖b n‖≤1)
    (fits : ∀ m ∈ I, ∀ n ∈ J, 0 < fold*(m*n) ∧ Odd (fold*(m*n)) ∧ fold*(m*n)≤center)
    {M N X : ℝ} (mp : 0 < M) (np : 0 < N)
    (mU : ∀ m∈I,(m:ℝ)≤2*M) (nU : ∀ n∈J,(n:ℝ)≤2*N)
    (tl : X/2 ≤ (center:ℝ)/(2*fold)) (tu : ((center:ℝ)+2*halfRadius width)/(2*fold) ≤ X)
    (test : BlockTest I J stop (X/2) X P A) :
    let r := (halfRadius width:ℝ)/((2*fold:ℕ):ℝ)
    ‖rectangle width center fold I J a b stop‖ ≤
      2*r*frequencyPrice P A (H-1:ℕ) + (32*r/π^2)*
        ∑ s∈P, A s*((M*N/r)^2*(H:ℝ)^s/(H:ℝ)^2)/(1-(2:ℝ)^(s-2)) := by
  let R := halfRadius width
  let scale := 2*fold
  let c : ℝ := (center:ℝ)+R
  let r : ℝ := (R:ℝ)/scale
  intro r'
  change ‖rectangle width center fold I J a b stop‖ ≤
    2*r*frequencyPrice P A (H-1:ℕ) + (32*r/π^2)*
        ∑ s∈P, A s*((M*N/r)^2*(H:ℝ)^s/(H:ℝ)^2)/(1-(2:ℝ)^(s-2))
  have rp : 0 < R := by unfold R halfRadius; omega
  have sp : 0 < scale := by unfold scale; omega
  have sP : (0:ℝ)<scale := by exact_mod_cast sp
  have rP : 0 < r := by unfold r; positivity
  let f (k : ℤ) := oddWeight k * scaledMode scale R I J a b stop c k
  have series := rectangle_series widthTwo I J a b stop fits
  change HasSum f _ at series
  have zero : f 0=0 := by simp [f,scaledMode,halfTentHighMode]
  have range_ok (t : ℝ) (ht : t ∈ Set.Icc (c-R) (c+R)) : t/scale ∈ Set.Icc (X/2) X := by
    have t₀ : (center:ℝ) ≤ t := by dsimp [c] at ht; linarith only [ht.1]
    have t₁ : t ≤ (center:ℝ)+2*R := by dsimp [c] at ht; linarith only [ht.2]
    have lo : (center:ℝ)/scale ≤ t/scale := div_le_div_of_nonneg_right t₀ sP.le
    have hi : t/scale ≤ ((center:ℝ)+2*R)/scale := div_le_div_of_nonneg_right t₁ sP.le
    exact ⟨tl.trans (by simpa [scale,Nat.cast_mul] using lo),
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
  have low_sign (neg : Bool) : ‖∑ k∈Ico 1 H,f (signed neg k)‖ ≤ r*frequencyPrice P A (H-1:ℕ) := by
    by_cases hh : H=1
    · have rzero : frequencyPrice P A 0 = 0 := by
        unfold frequencyPrice
        apply sum_eq_zero
        intro s hs
        rw [zero_rpow (ne_of_gt (rates s hs).1),mul_zero]
      simp [hh,rzero]
    let K := H-1
    have kp : 0 < K := by unfold K; omega
    have support : ∀ k∈Ico 1 H,0<k ∧ k<2*K := by
      intro k hk
      have h := mem_Ico.mp hk
      dsimp [K]
      omega
    have card : (Ico 1 H).card ≤ K := by simp [K,Nat.card_Ico]
    rw [mode_reindex]
    apply low_block_bound sp rp I J _ a b stop oddWeight ap bp
      (none_zero _ (fun k hk=>(support k hk).1) neg) c
    intro t ht
    exact test K kp _ support card neg a b oddWeight au bu (fun k _=>(oddWeight_unit k).le) _ (range_ok t ht)
  have low : ‖∑ k∈Ico 1 H,f k‖+‖∑ k∈Ico 1 H,f (-k:ℤ)‖ ≤ 2*r*frequencyPrice P A (H-1:ℕ) := by
    have h := add_le_add (low_sign false) (low_sign true)
    simpa only [signed_pos,signed_neg,two_mul,add_mul] using h
  let C := 32*(scale:ℝ)*M^2*N^2/(π^2*R)
  have C0 : 0≤C := by unfold C; positivity
  have high_sign (i : ℕ) (neg : Bool) :
      ‖∑ k∈Ico (H*2^i) (H*2^(i+1)),f (signed neg k)‖ ≤
      (16*(scale:ℝ)*M^2*N^2/(π^2*R*((H:ℝ)*2^i)^2))*frequencyPrice P A ((H:ℝ)*2^i) := by
    let K := H*2^i
    have kp : 0<K := by unfold K; positivity
    have rp' : (0:ℝ)<K := by exact_mod_cast kp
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
      (none_zero _ (fun k hk=>(support k hk).1) neg) mp np rp' c
    intro t ht
    apply test K kp _ support card neg _ _ _
    · exact fun m hm=>axisSquare_unit mp a m (mU m hm) (au m hm)
    · exact fun n hn=>axisSquare_unit np b n (nU n hn) (bu n hn)
    · intro k hk
      obtain ⟨u,hu,eq⟩ := mem_map.mp hk
      apply frequencySquare_unit oddWeight k kp _ (oddWeight_unit k).le
      rw [←eq,signed_natAbs]
      exact (mem_Ico.mp hu).1
    · exact range_ok t ht
  have high (i : ℕ) :
      ‖∑ k∈Ico (H*2^i) (H*2^(i+1)),f k‖ + ‖∑ k∈Ico (H*2^i) (H*2^(i+1)),f (-k:ℤ)‖ ≤
        C*∑ s∈P, A s*((H:ℝ)*2^i)^s/((H:ℝ)*2^i)^2 := by
    have h := add_le_add (high_sign i false) (high_sign i true)
    simp only [signed_pos,signed_neg] at h
    refine h.trans_eq ?_
    simp only [frequencyPrice,←sum_div,C]
    ring
  refine (sum_bands series zero hp P A A0 (fun s hs=>(rates s hs).2) C0 low high).trans_eq ?_
  congr 1
  rw [mul_sum,mul_sum]
  apply sum_congr rfl
  intro s hs
  unfold C r
  field_simp [sP.ne',show (0:ℝ) < R by exact_mod_cast rp,Real.pi_pos.ne']

/-- For each actual dyadic box, the global tent price is the smaller of
its two available analytic estimates. The complete signed Fourier
series and the oscillatory bound are shared across both cases. -/
theorem prices {width center fold M N : ℕ} {X E rho : ℝ}
    (widthTwo : 2 ≤ width) (fp : 0<fold) (mp : 0<M) (np : 0<N) (xp : 0<X)
    (I J : Finset ℕ) (a b : ℕ→ℂ) (stop : ℕ → ℕ)
    (long : I⊆Ico M (2*M)) (short : ∀ n∈J,N≤n ∧ n<2*N ∧ Odd n)
    (recip : (∑ m∈I,1/(m:ℝ)^2)≤E) (density : (J.card:ℝ)≤rho*N) (rho0 : 0≤rho)
    (au : ∀ m∈I,‖a m‖≤1) (bu : ∀ n∈J,‖b n‖≤1)
    (fits : ∀ m ∈ I,∀ n ∈ J,0 < fold*(m*n) ∧ Odd (fold*(m*n)) ∧ fold*(m*n)≤center)
    (tl : X/2 ≤ (center:ℝ)/(2*fold)) (tu : ((center:ℝ)+2*halfRadius width)/(2*fold) ≤ X) :
    let r := (halfRadius width:ℝ)/((2*fold:ℕ):ℝ)
    let Q := (M:ℝ)*N/(2*r)
    ‖rectangle width center fold I J a b stop‖ ≤
      r*min (uniformPrice M N X E rho Q) (smallPrice M N X E rho Q) := by
  intro r Q
  have rp : 0<r := by
    have wd : 0<halfRadius width := by unfold halfRadius; omega
    dsimp [r]
    positivity
  have qp : 0<Q := by dsimp [Q]; positivity
  let A := coeff M N X E rho
  have A0 : ∀ s∈powers,0≤A s := fun s _ => positivity_coeff _ _ _ _ _ rho0 s
  have rr : ∀ s∈powers,0<s ∧ s<2 := rates
  let H := ⌈5*Q⌉₊
  have hp : 0<H := Nat.ceil_pos.mpr (by positivity)
  have raw (K : ℕ) (kp : 0<K) := rectangle_bound_at_cutoff (M:=(M:ℝ)) (N:=(N:ℝ)) widthTwo fp kp powers A A0 rr
    I J a b stop (fun m hm=>mp.trans_le (mem_Ico.mp (long hm)).1) (fun n hn=>np.trans_le (short n hn).1)
    au bu fits (by exact_mod_cast mp) (by exact_mod_cast np)
    (fun m hm=>by exact_mod_cast (mem_Ico.mp (long hm)).2.le)
    (fun n hn=>by exact_mod_cast (short n hn).2.1.le) tl tu
    (MonotoneGateBlockTestAudit.block_test mp np xp I J stop long recip short density rho0)
  have qEq : (M:ℝ)*N/r=2*Q := by unfold Q; ring
  rw [mul_min_of_nonneg _ _ rp.le]
  apply le_min
  · have estimate := raw H hp
    change _ ≤ 2*r*frequencyPrice powers A (H-1:ℕ)+(32*r/π^2)*
      ∑ s∈powers,A s*(((M:ℝ)*N/r)^2*(H:ℝ)^s/(H:ℝ)^2)/(1-(2:ℝ)^(s-2)) at estimate
    rw [doubleQ _ _ _ _ _ _ qEq] at estimate
    exact estimate.trans ((cutoff_fee qp rp.le powers A A0 rr).trans
      (mul_le_mul_of_nonneg_left (fee_normalize M N X E rho Q qp.le rho0) rp.le))
  · have estimate := raw 1 (by decide)
    simp only [Nat.sub_self,Nat.cast_zero,Nat.cast_one] at estimate
    change _ ≤ 2*r*frequencyPrice powers A 0+(32*r/π^2)*
      ∑ s∈powers,A s*(((M:ℝ)*N/r)^2*(1:ℝ)^s/(1:ℝ)^2)/(1-(2:ℝ)^(s-2)) at estimate
    have norm := doubleQ powers A 1 r _ Q qEq
    simp only [Nat.cast_one] at norm
    rw [norm,empty_low_fee powers A (fun s hs=>(rr s hs).1)] at estimate
    exact estimate.trans (mul_le_mul_of_nonneg_left (low_fee_normalize M N X E rho Q rho0) rp.le)

#print axioms rectangle_bound_at_cutoff
#print axioms prices

end
end OppermannP2.MonotoneGateTentPriceAudit
