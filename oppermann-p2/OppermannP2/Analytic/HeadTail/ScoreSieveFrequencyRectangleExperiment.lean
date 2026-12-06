import OppermannP2.Analytic.HeadTail.ScoreSieveBlockFourierExperiment
import OppermannP2.Analytic.HeadTail.ScoreSieveFrequencyTailExperiment

/-! The complete odd tent is estimated with one simultaneous-frequency
query per signed low block and three per signed high block. -/

namespace OppermannP2.ScoreSieveFrequencyRectangleExperiment

open Finset Real LegendreP2.Bilinear
open ScoreSieveBlockFourierExperiment ScoreSieveFrequencyTailExperiment
open scoped ComplexConjugate

noncomputable section

def signed (neg : Bool) : ℕ ↪ ℤ where
  toFun k := if neg then -(k:ℤ) else k
  inj' := by cases neg <;> simp [Function.Injective]

@[simp] theorem signed_pos (k : ℕ) : signed false k = k := rfl
@[simp] theorem signed_neg (k : ℕ) : signed true k = -(k:ℤ) := rfl
@[simp] theorem signed_natAbs (neg : Bool) (k : ℕ) : (signed neg k).natAbs = k := by
  cases neg <;> simp

private theorem axisSquare_unit {M : ℝ} (mp : 0 < M) (a : ℕ→ℂ) (m : ℕ)
    (hi : (m:ℝ) ≤ 2*M) (unit : ‖a m‖ ≤ 1) : ‖axisSquare M a m‖ ≤ 1 := by
  have ratio : (m:ℝ)/(2*M) ≤ 1 := (div_le_one (by positivity)).mpr hi
  have ratio0 : 0 ≤ (m:ℝ)/(2*M) := by positivity
  unfold axisSquare
  simp only [norm_mul,norm_pow,norm_div,Complex.norm_natCast,Complex.norm_ofNat,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos mp]
  exact (mul_le_of_le_one_right (norm_nonneg _) (by simpa using pow_le_pow_left₀ ratio0 ratio 2)).trans unit

private theorem frequencySquare_unit {R : ℕ} (w : ℤ→ℂ) (k : ℤ)
    (rp : 0 < R) (hi : R ≤ k.natAbs) (unit : ‖w k‖ ≤ 1) : ‖frequencySquare R w k‖ ≤ 1 := by
  have pos : (0:ℝ) < k.natAbs := by exact_mod_cast rp.trans_le hi
  have upper : (R:ℝ)/(k.natAbs:ℝ) ≤ 1 := (div_le_one pos).mpr (by exact_mod_cast hi)
  have p : 0 ≤ (R:ℝ)/(k.natAbs:ℝ) := by positivity
  unfold frequencySquare
  have normInt : ‖(k:ℂ)‖ = (k.natAbs:ℝ) := by rw [Complex.norm_intCast,←Int.cast_abs,←Int.natCast_natAbs,Int.cast_natCast]
  simp only [norm_mul,norm_pow,norm_div,Complex.norm_real,Real.norm_natCast,normInt]
  exact (mul_le_of_le_one_right (norm_nonneg _) (by simpa using pow_le_pow_left₀ p upper 2)).trans unit

def oddWeight (k : ℤ) : ℂ := conj (phase ((k:ℝ)/2))

@[simp] theorem oddWeight_unit (k : ℤ) : ‖oddWeight k‖ = 1 := by
  rw [oddWeight,Complex.norm_conj,phase_norm]

def frequencyPrice (P : Finset ℝ) (A : ℝ→ℝ) (R : ℝ) : ℝ := ∑ s∈P,A s*R^s

/-- One-sign queries of at most `R` positive frequency indices strictly
below `2 R`. The coefficients may differ independently on each axis. -/
def BlockTest (I J : Finset ℕ) (tlo thi : ℝ) (P : Finset ℝ) (A : ℝ→ℝ) : Prop :=
  ∀ (R : ℕ), 0 < R → ∀ U : Finset ℕ, (∀ k ∈ U, 0 < k ∧ k<2*R) → U.card ≤ R →
    ∀ (neg : Bool) (a b : ℕ→ℂ) (w : ℤ→ℂ),
      (∀ m∈I,‖a m‖≤1) → (∀ n∈J,‖b n‖≤1) → (∀ k∈U.map (signed neg),‖w k‖≤1) →
       ∀ t∈Set.Icc tlo thi, ‖blockPhase I J (U.map (signed neg)) a b w t‖ ≤ frequencyPrice P A R

/-- Raw signed Fourier bound with an integer cutoff. Turning `H` into
`ceil(5Q)` gives a uniform price, while `H=1` gives the useful small-Q
diagonal price with exactly zero low contribution. -/
theorem rectangle_bound_at_cutoff {width center fold H : ℕ} (widthTwo : 2 ≤ width) (fp : 0 < fold)
    (hp : 0 < H) (P : Finset ℝ) (A : ℝ→ℝ)
    (A0 : ∀ s∈P,0≤A s) (rates : ∀ s∈P,0<s ∧ s<2)
    (I J : Finset ℕ) (a b : ℕ→ℂ) (ap : ∀ m ∈ I, 0 < m) (bp : ∀ n ∈ J, 0 < n)
    (au : ∀ m∈I,‖a m‖≤1) (bu : ∀ n∈J,‖b n‖≤1)
    (fits : ∀ m ∈ I, ∀ n ∈ J, 0 < fold*(m*n) ∧ Odd (fold*(m*n)) ∧ fold*(m*n)≤center)
    {M N X : ℝ} (mp : 0 < M) (np : 0 < N)
    (mU : ∀ m∈I,(m:ℝ)≤2*M) (nU : ∀ n∈J,(n:ℝ)≤2*N)
    (tl : X/2 ≤ (center:ℝ)/(2*fold)) (tu : ((center:ℝ)+2*halfRadius width)/(2*fold) ≤ X)
    (test : BlockTest I J (X/2) X P A) :
    let r := (halfRadius width:ℝ)/((2*fold:ℕ):ℝ)
    ‖ScoreSieveOddTent.rectangle width center fold I J a b‖ ≤
      2*r*frequencyPrice P A (H-1:ℕ) + (32*r/π^2)*
        ∑ s∈P, A s*((M*N/r)^2*(H:ℝ)^s/(H:ℝ)^2)/(1-(2:ℝ)^(s-2)) := by
  let R := halfRadius width
  let scale := 2*fold
  let c : ℝ := (center:ℝ)+R
  let r : ℝ := (R:ℝ)/scale
  intro r'
  change ‖ScoreSieveOddTent.rectangle width center fold I J a b‖ ≤
    2*r*frequencyPrice P A (H-1:ℕ) + (32*r/π^2)*
        ∑ s∈P, A s*((M*N/r)^2*(H:ℝ)^s/(H:ℝ)^2)/(1-(2:ℝ)^(s-2))
  have rp : 0 < R := by unfold R halfRadius; omega
  have sp : 0 < scale := by unfold scale; omega
  have sP : (0:ℝ)<scale := by exact_mod_cast sp
  have rP : 0 < r := by unfold r; positivity
  let f (k : ℤ) := oddWeight k * ScoreSieveOddTent.scaledMode scale R I J a b c k
  have series := ScoreSieveOddTent.rectangle_series widthTwo I J a b fits
  change HasSum f _ at series
  have zero : f 0=0 := by simp [f,ScoreSieveOddTent.scaledMode,halfTentHighMode]
  have range_ok (t : ℝ) (ht : t ∈ Set.Icc (c-R) (c+R)) : t/scale ∈ Set.Icc (X/2) X := by
    have t₀ : (center:ℝ) ≤ t := by dsimp [c] at ht; linarith only [ht.1]
    have t₁ : t ≤ (center:ℝ)+2*R := by dsimp [c] at ht; linarith only [ht.2]
    have lo : (center:ℝ)/scale ≤ t/scale := div_le_div_of_nonneg_right t₀ sP.le
    have hi : t/scale ≤ ((center:ℝ)+2*R)/scale := div_le_div_of_nonneg_right t₁ sP.le
    exact ⟨tl.trans (by simpa [scale,Nat.cast_mul] using lo),
      (by simpa [scale,Nat.cast_mul] using hi.trans (by simpa [scale,Nat.cast_mul,R] using tu))⟩
  have mode_reindex (U : Finset ℕ) (neg : Bool) :
      (∑ k∈U,f (signed neg k)) = blockMode scale R I J (U.map (signed neg)) a b oddWeight c := by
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
    apply low_block_bound sp rp I J _ a b oddWeight ap bp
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
    apply high_block_bound rp I J _ a b oddWeight ap bp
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

#print axioms rectangle_bound_at_cutoff

end
end OppermannP2.ScoreSieveFrequencyRectangleExperiment
