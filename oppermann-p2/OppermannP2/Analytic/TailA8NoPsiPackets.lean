import OppermannP2.Analytic.TailA8NoPsiPrice

/-! The analytic packet inputs for the A8 sieve have no further finite ψ-band premise. -/

namespace OppermannP2.TailA8Repriced.NoFinitePsi

open Finset Real Chebyshev LegendreP2
open DyadicPrimeMass DusartReduction DyadicRosserSchedule DyadicBlockMachine
open Rosser.Groups Rosser.Groups.VectorWords
open scoped Nat

noncomputable section

open private TailA8Repriced.floor_div TailA8Repriced.edge_mono from
  OppermannP2.Analytic.TailA8RepricedSound
open private TailA8Repriced.fractionalSqrt_checked from OppermannP2.Analytic.TailA8NoPsiPrice

private theorem rounded_mass (rh : RiemannHypothesis) (unit : ℕ) {k : ℕ} (hk : 100 ≤ k) :
    (low unit k:ℝ) ≤ unit*(∑ p∈blockPrimes (k+1), (p:ℝ)⁻¹) ∧
    (unit:ℝ)*(∑ p∈blockPrimes (k+1), (p:ℝ)⁻¹) ≤ high unit k := by
  let den := 4000*fractionalSqrt (k%8)*2^(k/8)
  let e : ℝ := 63*(k:ℝ)*1000/(den:ℝ)
  let m := ∑ p∈blockPrimes (k+1), (p:ℝ)⁻¹
  have k0 : 0<k := by omega
  have dp : 0<den := by
    have b := (TailA8Repriced.fractionalSqrt_checked ⟨k%8,Nat.mod_lt _ (by decide)⟩).1
    unfold den
    positivity
  have ab := TailA8Sound.block_bounds_of_error (e:=e) (by omega : 88 ≤ k)
    (by
      have h := TailA8Repriced.error_without_finite_psi rh hk
      simpa only [e,den,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow] using h)
  dsimp only at ab
  have un : (0:ℝ) ≤ unit := Nat.cast_nonneg _
  have ll := mul_le_mul_of_nonneg_left ab.1 un
  have uu := mul_le_mul_of_nonneg_left ab.2 un
  change (unit:ℝ)*(1/(k:ℝ) - (1/(k:ℝ))^2/2-e) ≤ unit*m at ll
  change (unit:ℝ)*m ≤ unit*(1/(k:ℝ) - (1/(k:ℝ))^2/2+(1/(k:ℝ))^3/3+e) at uu
  have err := coeff_up (63*k*1000*unit) den dp
  have er : (unit:ℝ)*e ≤ errorWord unit k := by
    push_cast at err
    convert err using 1
    unfold e
    · ring
    · rfl
  have dl := TailA8Repriced.floor_div unit k k0
  have du := coeff_up unit k k0
  have sl := TailA8Repriced.floor_div unit (2*k^2) (by positivity)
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
        rw [Nat.sub_sub,Nat.sub_eq_zero_of_le (le_of_not_ge fit)]
      rw [zero,Nat.cast_zero]
      positivity
  · unfold high
    push_cast [Nat.cast_sub sub_ok]
    simp only [div_eq_mul_inv, mul_inv_rev, one_mul, inv_pow] at uu er du sl cu ⊢
    linarith only [uu,er,du,sl,cu]

private theorem size_checks : ∀ i : Fin 148,
    let k := 100+i.val
    let x := 2^min 50 (k/4)
    2≤x ∧ 0<low Q k ∧ high Q k<Q ∧ hNum x (high Q k)<Q ∧ 0<(repricedPacket k).ell 1 := by
  decide +kernel

private theorem early_error {v : ℕ} (va : 88 < v) (vb : v < 101) :
    |D (boundary (v-1+1))-D (boundary (v-1))| ≤ 13/(((v-1:ℕ):ℝ)*(2:ℝ)^((v-1)/8)) := by
  apply TailA8Sound.buthe_quarter_error_of_local (by omega)
  intro t ht
  have low : (2:ℝ)^22 ≤ t := by
    refine (show (2:ℝ)^22 = boundary 88 from ?_).le.trans ((TailA8Repriced.edge_mono (by omega)).trans ht.1)
    rw [boundary]
    norm_num only [Nat.cast_ofNat]
  have hi : t ≤ SparsePsiEarly.bound := by
    refine ht.2.trans ((TailA8Repriced.edge_mono (by omega : v-1+1 ≤ 100)).trans ?_)
    norm_num [boundary,show (100:ℝ)/4 = ((25:ℕ):ℝ) by norm_num,rpow_natCast]
  have h := SparsePsiEarly.theta_both ((by norm_num : (1427:ℝ) ≤ 2^22).trans low) hi
  exact ⟨h.1,by linarith only [h.2,sqrt_nonneg t]⟩

/-- The 148 repriced packets and all their fallback packets have certified reciprocal mass. -/
theorem packet_and_skip (rh : RiemannHypothesis) (theta : Theta4)
    {v : ℕ} (endp : v ≤ 8192) :
    (hybridPacket v).Sound (bucket v) ∧ ((hybridPacket v).ell 1=0 ↔ primes v=[]) := by
  by_cases reprice : 101 ≤ v ∧ v ≤ 248
  · let k := v-1
    have lo : 100 ≤ k := by dsimp [k]; omega
    have hi : k+1 ≤ 248 := by dsimp [k]; omega
    have eq : k+1 = v := by dsimp [k]; omega
    have size := size_checks ⟨k-100,by omega⟩
    dsimp only at size
    rw [show 100+(k-100)=k by omega] at size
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
    exact TailA8Sound.packet_and_skip_of_error theta endp (fun va vb =>
      early_error va (by omega))

open ScoredSieve
open private TailA8Sound.plain from OppermannP2.Analytic.TailA8Sound

theorem physical (rh : RiemannHypothesis) (htheta : Theta4)
    {Z j : ℕ} {w : Words} (done_ : run Z=some w) (cap : Z≤8192)
    {v : ℕ} (lim : v≤Z) (hj : j<ScoredSieve.Model.levels) (b : Bool) (x : ℝ) :
    relative (atThreshold v x) b j ≤ frac ((state v).cell ScoredSieve.Model.levels b j) := by
  have phys (i) (hi : i≤Z) := packet_and_skip rh htheta (hi.trans cap)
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

#print axioms packet_and_skip
#print axioms physical

end

end OppermannP2.TailA8Repriced.NoFinitePsi
