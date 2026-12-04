import OppermannP2.Analytic.AdaptiveD9IntegratedBracketsVerified
import OppermannP2.Analytic.ReciprocalCertificate.T131072G4.Complete268435456

/-! For the twelve prime blocks between 2^25 and 2^28, replace the
integrated reciprocal price with the checked compact reciprocal bound. -/

namespace OppermannP2.AdaptiveD9CompactPackets

open Finset Real LegendreP2 DusartReduction DyadicPrimeMass DyadicRosserSchedule DyadicBlockMachine
open Rosser.Groups Rosser.Groups.VectorWords
open TailA8Repriced.NoFinitePsi (hybridPacket)
open private TailA8Repriced.floor_div TailA8Repriced.edge_mono from OppermannP2.Analytic.TailA8RepricedSound

set_option Elab.async false
set_option maxRecDepth 12000

private def lower (unit k : ℕ) : ℕ := unit/k - Elementary.up unit (2*k^2) - Elementary.up unit 20000
private def upper (unit k : ℕ) : ℕ := Elementary.up unit k - unit/(2*k^2) +
  Elementary.up unit (3*k^3) + Elementary.up unit 20000

private def compactPacket (k : ℕ) : Packet := implicitPacket (2^min 50 (k/4)) (lower Q k) (upper Q k)

def packet (v : ℕ) : Packet := if 101 ≤ v ∧ v ≤ 112 then compactPacket (v-1) else hybridPacket v

private theorem compact_error {k : ℕ} (lo : 100 ≤ k) (hi : k+1 ≤ 112) :
    |D (boundary (k+1))-D (boundary k)| ≤ 1/20000 := by
  have start : (2:ℝ)^25 = boundary 100 := by norm_num [boundary,show (100:ℝ)/4=(25:ℕ) by norm_num,rpow_natCast]
  have stop : boundary 112 = (268435456:ℝ) := by norm_num [boundary,show (112:ℝ)/4=(28:ℕ) by norm_num,rpow_natCast]
  have l := start.le.trans (TailA8Repriced.edge_mono lo)
  have u := (TailA8Repriced.edge_mono hi).trans stop.le
  have both := ButheTransfer.ReciprocalBins.reciprocalAbsoluteLate l
    ((TailA8Repriced.edge_mono (Nat.le_succ k)).trans u) (l.trans (TailA8Repriced.edge_mono (Nat.le_succ k))) u
  exact both.trans_eq (by norm_num)

private theorem mass (unit : ℕ) {k : ℕ} (lo : 100 ≤ k) (hi : k+1 ≤ 112) :
    (lower unit k:ℝ) ≤ unit*(∑ p∈blockPrimes (k+1), (p:ℝ)⁻¹) ∧
    (unit:ℝ)*(∑ p∈blockPrimes (k+1), (p:ℝ)⁻¹) ≤ upper unit k := by
  have k0 : 0<k := by omega
  have estimate := TailA8Sound.block_bounds_of_error (e:=1/20000) (by omega : 88 ≤ k) (compact_error lo hi)
  dsimp only at estimate
  have e := coeff_up unit 20000 (by decide)
  have dl := TailA8Repriced.floor_div unit k k0
  have du := coeff_up unit k k0
  have sl := TailA8Repriced.floor_div unit (2*k^2) (by positivity)
  have su := coeff_up unit (2*k^2) (by positivity)
  have cu := coeff_up unit (3*k^3) (by positivity)
  push_cast at sl su cu e
  have un : (0:ℝ) ≤ unit := Nat.cast_nonneg _
  have ll := mul_le_mul_of_nonneg_left estimate.1 un
  have uu := mul_le_mul_of_nonneg_left estimate.2 un
  have sub_ok : unit/(2*k^2) ≤ Elementary.up unit k := by
    have kr : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    have cast : (k:ℝ) ≤ 2*(k:ℝ)^2 := by nlinarith only [kr,sq_nonneg ((k:ℝ)-1)]
    exact_mod_cast sl.trans ((div_le_div_of_nonneg_left un (by positivity : (0:ℝ)<k) cast).trans du)
  constructor
  · by_cases fit : Elementary.up unit (2*k^2)+Elementary.up unit 20000 ≤ unit/k
    · unfold lower
      rw [Nat.sub_sub,Nat.cast_sub fit,Nat.cast_add]
      simp only [div_eq_mul_inv,mul_inv_rev,one_mul,inv_pow] at ll e dl su ⊢
      linarith only [ll,e,dl,su]
    · have zero : lower unit k = 0 := by
        unfold lower
        rw [Nat.sub_sub,Nat.sub_eq_zero_of_le (le_of_not_ge fit)]
      rw [zero,Nat.cast_zero]
      positivity
  · unfold upper
    push_cast [Nat.cast_sub sub_ok]
    simp only [div_eq_mul_inv,mul_inv_rev,one_mul,inv_pow] at uu e du sl cu ⊢
    linarith only [uu,e,du,sl,cu]

private theorem size_checks : ∀ i : Fin 12,
    let k := 100+i.val
    let x := 2^min 50 (k/4)
    2≤x ∧ 0<lower Q k ∧ upper Q k<Q ∧ hNum x (upper Q k)<Q ∧ 0<(compactPacket k).ell 1 := by
  decide +kernel

theorem sound_and_skip_to8192 {v : ℕ} (cap : v ≤ 8192) :
    (packet v).Sound (bucket v) ∧ ((packet v).ell 1=0 ↔ primes v=[]) := by
  by_cases near : 101≤v ∧ v≤112
  · let k := v-1
    have lo : 100≤k := by dsimp [k]; omega
    have hi : k+1≤112 := by dsimp [k]; omega
    have eq : k+1=v := by dsimp [k]; omega
    have size := size_checks ⟨k-100,by omega⟩
    dsimp only at size
    rw [show 100+(k-100)=k by omega] at size
    have bounds := mass Q lo hi
    have checked : (compactPacket k).Sound (blockPrimes (k+1)) :=
      implicit_sound _ (fun _ hp=>(DyadicBlockMachine.mem_block.mp hp).1) size.1
        (fun _ hp=>smallest_in_block hp) bounds.1 bounds.2 size.2.2.1 size.2.2.2.1
    rw [packet,ite_eq_left near]
    have b : bucket v = blockPrimes v := by unfold bucket; rw [ite_eq_right (by omega : ¬v≤40)]
    constructor
    · rw [b,←eq]
      exact checked
    · apply iff_of_false size.2.2.2.2.ne'
      intro empty
      have h := block_set v
      rw [empty,b] at h
      simp only [eq,←h,List.toFinset_nil,sum_empty,mul_zero] at bounds
      exact (Nat.cast_pos.mpr size.2.1 : (0:ℝ)<lower Q k).not_ge bounds.1
  · rw [packet,ite_eq_right near]
    exact TailA8Repriced.NoFinitePsi.packet_and_skip TailPrimeInputsRH.rh CompactThetaCount.theta4 cap

theorem sound_and_skip {v : ℕ} (cap : v ≤ 280) :
    (packet v).Sound (bucket v) ∧ ((packet v).ell 1=0 ↔ primes v=[]) :=
  sound_and_skip_to8192 (cap.trans (by decide))

#print axioms sound_and_skip_to8192
#print axioms sound_and_skip

end OppermannP2.AdaptiveD9CompactPackets
