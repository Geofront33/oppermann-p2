import OppermannP2.Analytic.TailA8RepricedNumbers
import OppermannP2.Analytic.TailA8Sound
import OppermannP2.Analytic.SchoenfeldShortReciprocal
import OppermannP2.Analytic.ButheTransfer
import OppermannP2.Analytic.ExplicitChebyshevButheDirect

/-! The repriced A8 packets use the first Büthe band and the checked
Schoenfeld estimate on their respective prime arguments. -/

namespace OppermannP2.TailA8Repriced

open Finset Real Chebyshev LegendreP2
open DyadicPrimeMass DusartReduction DyadicRosserSchedule DyadicBlockMachine
open Rosser.Groups Rosser.Groups.VectorWords
open scoped Nat

noncomputable section

def EarlyTheta : Prop :=
  ∀ x : ℝ, (2:ℝ)^22 ≤ x → x ≤ boundary 142 →
    x-theta x ≤ 1.95*sqrt x ∧ theta x ≤ x

private theorem boundary_142_upper : boundary 142 ≤ 5*10^10 := by
  rw [boundary]
  norm_num only [Nat.cast_ofNat]
  rw [show (71:ℝ)/2 = ((35:ℕ):ℝ)+1/2 by norm_num,
    rpow_add (by norm_num : (0:ℝ)<2), rpow_natCast, ←sqrt_eq_rpow]
  calc
    _ ≤ (2:ℝ)^35*(1.42:ℝ) :=
      mul_le_mul_of_nonneg_left ((sqrt_le_iff).mpr (by norm_num)) (by positivity)
    _ ≤ _ := by norm_num

theorem earlyTheta_of_psi (early : ButheTransfer.PsiBand (5*10^10) 0.81) : EarlyTheta := by
  intro x start stop
  have lo : 1427 ≤ x := (by norm_num : (1427:ℝ) ≤ 2^22).trans start
  have xp : 0 ≤ x := (by norm_num : (0:ℝ) ≤ 2^22).trans start
  rcases lt_or_ge x (10^7) with small | big
  · have h : x ≤ 10000000 := by norm_num at small; exact small.le
    refine ⟨ExplicitChebyshevButhe.upper_sqrt_direct lo h, ?_⟩
    have sign := ExplicitChebyshevButhe.lower_sign_direct (by linarith : 1 ≤ x) h
    linarith only [sign,sqrt_nonneg x]
  · obtain ⟨bound,sign⟩ := ButheTransfer.theta_early_of_psi early big (stop.trans boundary_142_upper)
    exact ⟨bound, by linarith only [sign,sqrt_nonneg x]⟩

private theorem edge_mono {k l : ℕ} (h : k ≤ l) : boundary k ≤ boundary l :=
  rpow_le_rpow_of_exponent_le (by norm_num)
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by norm_num))

private theorem edge_pos (k : ℕ) : 0 < boundary k := rpow_pos_of_pos (by norm_num) _

theorem repriced_error (rh : RiemannHypothesis) {k : ℕ} (lo : 128 ≤ k) :
    |D (boundary (k+1))-D (boundary k)| ≤ 91*(k:ℝ)/(2000*(2:ℝ)^(k/8:ℕ)) := by
  let a := boundary k
  let b := boundary (k+1)
  have slope : log b - log a = log 2 / 4 := by
    dsimp only [a,b]
    rw [boundary_log,boundary_log]
    push_cast
    ring
  have base : (2:ℝ)^32 ≤ a := by
    refine (show (2:ℝ)^32 = boundary 128 from ?_).le.trans (edge_mono lo)
    rw [boundary]
    norm_num only [Nat.cast_ofNat]
  have ord : a ≤ b := edge_mono (Nat.le_succ _)
  have width : log (b/a) ≤ 1/2 := by
    rw [log_div (edge_pos _).ne' (edge_pos _).ne',slope]
    linarith only [log_two_lt_d9]
  have lower : (2:ℝ)^(k/8:ℕ) ≤ sqrt a := by
    rw [sqrt_eq_rpow, show a = (2:ℝ)^((k:ℝ)/4) by rfl, ←rpow_mul (by norm_num : (0:ℝ)≤2),
      ←rpow_natCast]
    apply rpow_le_rpow_of_exponent_le (by norm_num)
    have div : (((k/8)*8:ℕ):ℝ) ≤ k := by exact_mod_cast Nat.div_mul_le_self k 8
    push_cast at div
    linarith only [div]
  have top : log a ≤ 0.7*k/4 := by
    rw [show log a = (k:ℝ)/4*log 2 from boundary_log _]
    have h : log (2:ℝ) ≤ 0.7 := by linarith only [log_two_lt_d9]
    nlinarith only [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) k)]
  calc
    _ ≤ 0.26*(log a/sqrt a) := SchoenfeldUpstream.short_reciprocal_schoenfeld rh base ord width
    _ ≤ 0.26*((0.7*k/4)/(2:ℝ)^(k/8:ℕ)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      have p : (0:ℝ)<2^(k/8:ℕ) := by positivity
      exact (div_le_div_of_nonneg_right top (sqrt_nonneg _)).trans
        (div_le_div_of_nonneg_left (by positivity) p lower)
    _ = _ := by ring

private theorem floor_div (a b : ℕ) (hb : 0<b) : ((a/b:ℕ):ℝ) ≤ (a:ℝ)/b :=
  (le_div_iff₀ (Nat.cast_pos.mpr hb : (0:ℝ)<b)).mpr (by exact_mod_cast Nat.div_mul_le_self a b)

theorem rounded_mass (rh : RiemannHypothesis) (unit : ℕ) {k : ℕ} (hk : 142 ≤ k) :
    (low unit k:ℝ) ≤ unit*(∑ p∈blockPrimes (k+1), (p:ℝ)⁻¹) ∧
    (unit:ℝ)*(∑ p∈blockPrimes (k+1), (p:ℝ)⁻¹) ≤ high unit k := by
  let e : ℝ := 91*(k:ℝ)/(2000*(2:ℝ)^(k/8:ℕ))
  let m := ∑ p∈blockPrimes (k+1), (p:ℝ)⁻¹
  have k0 : 0<k := by omega
  have ab := TailA8Sound.block_bounds_of_error (e:=e) (by omega : 88 ≤ k)
    (repriced_error rh (by omega : 128 ≤ k))
  dsimp only at ab
  have un : (0:ℝ) ≤ unit := Nat.cast_nonneg _
  have ll := mul_le_mul_of_nonneg_left ab.1 un
  have uu := mul_le_mul_of_nonneg_left ab.2 un
  change (unit:ℝ)*(1/(k:ℝ) - (1/(k:ℝ))^2/2-e) ≤ unit*m at ll
  change (unit:ℝ)*m ≤ unit*(1/(k:ℝ) - (1/(k:ℝ))^2/2+(1/(k:ℝ))^3/3+e) at uu
  have err := coeff_up (91*k*unit) (2000*2^(k/8)) (by positivity)
  have er : (unit:ℝ)*e ≤ errorWord unit k := by
    unfold errorWord
    push_cast at err
    convert err using 1
    unfold e
    ring
  have dl := floor_div unit k k0
  have du := coeff_up unit k k0
  have sl := floor_div unit (2*k^2) (by positivity)
  have su := coeff_up unit (2*k^2) (by positivity)
  have cu := coeff_up unit (3*k^3) (by positivity)
  push_cast at sl su cu
  have sub_ok : unit/(2*k^2) ≤ Elementary.up unit k := by
    have kr : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    have cast : (k:ℝ) ≤ 2*(k:ℝ)^2 := by nlinarith only [kr,sq_nonneg ((k:ℝ)-1)]
    have h := div_le_div_of_nonneg_left un (by positivity : (0:ℝ)<k) cast
    exact_mod_cast sl.trans (h.trans du)
  constructor
  · by_cases fit : Elementary.up unit (2*k^2)+errorWord unit k ≤ unit/k
    · unfold low
      rw [Nat.sub_sub,Nat.cast_sub fit,Nat.cast_add]
      simp only [div_eq_mul_inv, mul_inv_rev, one_mul, inv_pow] at ll er dl su ⊢
      linarith only [ll,er,dl,su]
    · have zero : low unit k = 0 := by
        unfold low
        rw [Nat.sub_sub, Nat.sub_eq_zero_of_le (le_of_not_ge fit)]
      rw [zero,Nat.cast_zero]
      positivity
  · unfold high
    push_cast [Nat.cast_sub sub_ok]
    simp only [div_eq_mul_inv, mul_inv_rev, one_mul, inv_pow] at uu er du sl cu ⊢
    linarith only [uu,er,du,sl,cu]

private theorem size_checks : ∀ i : Fin 106,
    let k := 142+i.val
    let x := 2^min 50 (k/4)
    2≤x ∧ 0<low Q k ∧ high Q k<Q ∧ hNum x (high Q k)<Q ∧ 0<(repricedPacket k).ell 1 := by
  decide +kernel

theorem packet_and_skip (rh : RiemannHypothesis) (early : EarlyTheta) (htheta : Theta4)
    {v : ℕ} (endp : v ≤ 8192) :
    (hybridPacket v).Sound (bucket v) ∧ ((hybridPacket v).ell 1=0 ↔ primes v=[]) := by
  by_cases reprice : 143 ≤ v ∧ v ≤ 248
  · let k := v-1
    have lo : 142 ≤ k := by dsimp [k]; omega
    have hi : k+1 ≤ 248 := by dsimp [k]; omega
    have eq : k+1 = v := by dsimp [k]; omega
    have size := size_checks ⟨k-142,by omega⟩
    dsimp only at size
    rw [show 142+(k-142)=k by omega] at size
    have bounds := rounded_mass rh Q lo
    have sound : (repricedPacket k).Sound (blockPrimes (k+1)) := by
      exact implicit_sound _ (fun _ hp=>(DyadicBlockMachine.mem_block.mp hp).1) size.1
        (fun _ hp=>smallest_in_block hp) bounds.1 bounds.2 size.2.2.1 size.2.2.2.1
    rw [hybridPacket,ite_eq_left reprice]
    have b : bucket v = blockPrimes v := by unfold bucket; rw [ite_eq_right (by omega : ¬v≤40)]
    constructor
    · rw [b,←eq]
      exact sound
    · apply iff_of_false size.2.2.2.2.ne'
      intro empty
      have h := block_set v
      rw [empty,b] at h
      simp only [eq, ←h,List.toFinset_nil,sum_empty,mul_zero] at bounds
      exact (Nat.cast_pos.mpr size.2.1 : (0:ℝ)<low Q k).not_ge bounds.1
  · rw [hybridPacket,ite_eq_right reprice]
    apply TailA8Sound.packet_and_skip_of_error htheta endp
    intro va vb
    apply TailA8Sound.buthe_quarter_error_of_local (by omega)
    intro t ht
    apply early t
    · refine (show (2:ℝ)^22 = boundary 88 from ?_).le.trans ((edge_mono (by omega)).trans ht.1)
      rw [boundary]
      norm_num only [Nat.cast_ofNat]
    · exact ht.2.trans (edge_mono (by omega))

open ScoredSieve
open private TailA8Sound.plain from OppermannP2.Analytic.TailA8Sound

theorem physical (rh : RiemannHypothesis) (early : EarlyTheta) (htheta : Theta4)
    {Z j : ℕ} {w : Words} (done_ : run Z=some w) (cap : Z≤8192)
    {v : ℕ} (lim : v≤Z) (hj : j<ScoredSieve.Model.levels) (b : Bool) (x : ℝ) :
    relative (atThreshold v x) b j ≤ frac ((state v).cell ScoredSieve.Model.levels b j) := by
  have phys (i) (hi : i≤Z) := packet_and_skip rh early htheta (hi.trans cap)
  have checked (i) (lt : i<Z) (sign) (t) (ht : t<ScoredSieve.Model.levels) :
      errorFloorFor hybridPacket ScoredSieve.Model.levels (i+1) noClip
        ((state i).cell ScoredSieve.Model.levels) sign t ≤
        (state (i+1)).cell ScoredSieve.Model.levels sign t := by
    have sound := (phys (i+1) (Nat.succ_le_of_lt lt)).1
    have next := step done_ lt
    rcases eq_or_ne ((hybridPacket (i+1)).ell 1) 0 with empty|active
    · have e := column_skip empty next
      simp only [errorFloorFor, ite_eq_left empty, e, le_refl]
    · have h := column_get (b:=sign) sound.base (by omega) active next ht (Or.inl rfl)
      simpa [errorFloorFor,active,noClip] using h
  have full := model_induction_for hybridPacket (fun i hv => (phys i hv).1)
    (fun i hv => (phys i hv).2) noClip (fun i => (state i).cell ScoredSieve.Model.levels) checked v lim b j hj
  exact (relative_below _ x (decreasing _ v) (fun _ h => pr h) (fun _ h => TailA8Sound.plain h) b j).trans full

#print axioms earlyTheta_of_psi
#print axioms rounded_mass
#print axioms physical

end

end OppermannP2.TailA8Repriced
