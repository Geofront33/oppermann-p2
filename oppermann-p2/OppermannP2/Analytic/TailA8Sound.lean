/-
Adapted from the Apache-2.0 LegendreP2 developments
DyadicButheMass, DyadicButheRounding, DyadicButhePackets,
DyadicModelPackets, DyadicOuterPacketRange, ScoredSievePartial, and
ScoredSieveModel. The Oppermann checkpoint uses the same recurrence.
-/
import LegendreP2.ScoredSieveModel

namespace OppermannP2.TailA8Sound

open LegendreP2 Finset Real MeasureTheory
open LegendreP2.DyadicPrimeMass LegendreP2.DusartReduction
open LegendreP2.DyadicBlockMachine

noncomputable section

/-- The one-sided Chebyshev estimates used in the A8 packet proof.
The first packet starts at the real boundary 2^22. -/
def ButheA8 : Prop :=
  ∀ x : ℝ, (2:ℝ)^22 ≤ x → x ≤ 10^19 →
    x - Chebyshev.theta x ≤ 1.95 * √x ∧ Chebyshev.theta x ≤ x

section Mass

private theorem edge_mono {a b : ℕ} (h : a≤b) : boundary a≤boundary b :=
  Real.rpow_le_rpow_of_exponent_le (by norm_num) (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by norm_num))

/-- The actual quarter-bit endpoints in the range of Büthe's Theorem 2.
The denominator is an integer power usable directly in a fixed-point witness. -/
theorem buthe_quarter_error_of_local {k : ℕ} (lower : 88≤k)
    (buthe : ∀ t ∈ Set.Icc (boundary k) (boundary (k+1)),
      t-Chebyshev.theta t ≤ 1.95*sqrt t ∧ Chebyshev.theta t ≤ t) :
    |D (boundary (k+1))-D (boundary k)|≤13/((k:ℝ)*(2:ℝ)^(k/8)) := by
  let a:=boundary k
  let b:=boundary (k+1)
  have mono : a≤b:=edge_mono (Nat.le_succ k)
  have small : (2:ℝ)^22≤a := by
    refine le_trans ?_ (edge_mono lower)
    norm_num [boundary,show (88:ℝ)/4=(22:ℕ) by norm_num,rpow_natCast]
  have signed (t : ℝ) (ht : t∈Set.Icc a b) : -(1.95*√b)≤E t ∧ E t≤0 := by
    obtain ⟨one,two⟩ := buthe t ht
    have root:=Real.sqrt_le_sqrt ht.2
    unfold E;constructor <;> linarith only [one,two,root,Real.sqrt_nonneg t]
  have ab := signed_mass_error (by linarith : 1<a) mono signed
  have pa : 0<a:=by linarith
  have lk : (0.69:ℝ)*k/4≤log a := by
    rw [show log a=(k:ℝ)/4*log 2 from boundary_log k]
    nlinarith only [mul_le_mul_of_nonneg_right Real.log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) k),Nat.cast_nonneg (α:=ℝ) k]
  have pk : 0<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have lpos := log_pos (by linarith : 1<a)
  have pw : 0<(2:ℝ)^(k/8):=by positivity
  have root (j : ℕ) : √(boundary j)=(2:ℝ)^((j:ℝ)/8) := by
    rw [sqrt_eq_rpow,boundary,←rpow_mul (by norm_num : 0≤(2:ℝ))]
    congr 1;ring
  have half : (2:ℝ)^(k/8)≤√a := by
    rw [show √a=(2:ℝ)^((k:ℝ)/8) from root k,←Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<8)).mpr
    exact_mod_cast Nat.div_mul_le_self k 8
  have step : (2:ℝ)^(1/8:ℝ) ≤ 1.1 := by
    apply (pow_le_pow_iff_left₀ (Real.rpow_nonneg (by norm_num) _) (by norm_num) (by decide : 8≠0)).mp
    rw [←Real.rpow_mul_natCast (by norm_num : 0≤(2:ℝ))];norm_num
  have rb : √b≤1.1*√a := by
    rw [show √b=(2:ℝ)^(((k+1:ℕ):ℝ)/8) from root _,show √a=(2:ℝ)^((k:ℝ)/8) from root k]
    push_cast
    rw [add_div,rpow_add (by norm_num : 0<(2:ℝ)),mul_comm]
    gcongr
  apply ab.trans
  unfold g
  rw [←div_eq_mul_inv]
  apply (div_le_div_iff₀ (mul_pos pa lpos) (mul_pos pk pw)).mpr
  have den := mul_le_mul_of_nonneg_left lk pa.le
  have prod := mul_le_mul rb half (le_of_lt pw) (by positivity)
  rw [mul_assoc,Real.mul_self_sqrt pa.le] at prod
  nlinarith only [mul_le_mul_of_nonneg_right prod pk.le,den,mul_nonneg pa.le pk.le]

/-- The actual quarter-bit endpoints in the range of Büthe's Theorem 2.
The denominator is an integer power usable directly in a fixed-point witness. -/
theorem buthe_quarter_error (buthe : ButheA8) {k : ℕ} (lower : 88≤k) (upper : k+1≤248) :
    |D (boundary (k+1))-D (boundary k)|≤13/((k:ℝ)*(2:ℝ)^(k/8)) :=
  buthe_quarter_error_of_local lower (fun t ht => by
    apply buthe t
    · refine le_trans ?_ ((edge_mono lower).trans ht.1)
      norm_num [boundary,show (88:ℝ)/4=(22:ℕ) by norm_num,rpow_natCast]
    · refine ht.2.trans ((edge_mono upper).trans ?_)
      norm_num [boundary,show (248:ℝ)/4=(62:ℕ) by norm_num,rpow_natCast])

/-- Both directed bounds for the actual Rosser prime block. -/
theorem block_bounds_of_error {k : ℕ} {e : ℝ} (lower : 88≤k)
    (error : |D (boundary (k+1))-D (boundary k)|≤e) :
    let u := 1/(k:ℝ)
    let mass := ∑p∈DyadicBlockMachine.blockPrimes (k+1),(p:ℝ)⁻¹
    u-u^2/2-e≤mass ∧ mass≤u-u^2/2+u^3/3+e := by
  dsimp only
  have er:=abs_le.mp error
  have pk : 0<(k:ℝ):=by exact_mod_cast (show 0<k by omega)
  have l2:=log_pos (by norm_num : (1:ℝ)<2)
  have ratio : log (log (boundary (k+1)))-log (log (boundary k))=log (1+1/(k:ℝ)) := by
    rw [boundary_log,boundary_log,←Real.log_div (by positivity) (by positivity)]
    congr 1;push_cast;field_simp
  have ls:=log_bounds (show 0≤1/(k:ℝ) by positivity)
  rw [DyadicBlockMachine.block_eq_dyadic (by omega : 4<k)]
  simp only [←one_div,block,PrimeMass.bin_eq (Nat.floor_mono (edge_mono (Nat.le_succ k)))]
  unfold D at er
  constructor <;> linarith only [er.1,er.2,ls.1,ls.2,ratio]

theorem buthe_block_bounds_of_error {k : ℕ} (lower : 88≤k)
    (error : |D (boundary (k+1))-D (boundary k)|≤13/((k:ℝ)*(2:ℝ)^(k/8))) :
    let u := 1/(k:ℝ)
    let e := 13/((k:ℝ)*(2:ℝ)^(k/8))
    let mass := ∑p∈DyadicBlockMachine.blockPrimes (k+1),(p:ℝ)⁻¹
    u-u^2/2-e≤mass ∧ mass≤u-u^2/2+u^3/3+e :=
  block_bounds_of_error lower error

theorem buthe_block_bounds (buthe : ButheA8) {k : ℕ} (lower : 88≤k) (upper : k+1≤248) :
    let u := 1/(k:ℝ)
    let e := 13/((k:ℝ)*(2:ℝ)^(k/8))
    let mass := ∑p∈DyadicBlockMachine.blockPrimes (k+1),(p:ℝ)⁻¹
    u-u^2/2-e≤mass ∧ mass≤u-u^2/2+u^3/3+e :=
  buthe_block_bounds_of_error lower (buthe_quarter_error buthe lower upper)

private theorem floor_div (m n : ℕ) (hn : 0<n) : ((m/n:ℕ):ℝ) ≤ (m:ℝ)/n :=
  (le_div_iff₀ (Nat.cast_pos.mpr hn : (0:ℝ)<n)).mpr (by exact_mod_cast Nat.div_mul_le_self m n)

/-- The integer endpoints enclose the true reciprocal mass in every eligible block,
with an arbitrary fixed-point unit. -/
theorem buthe_rounded_of_error (Q : ℕ) {k : ℕ}
    (start : 88≤k) (error : |D (boundary (k+1))-D (boundary k)|≤13/((k:ℝ)*(2:ℝ)^(k/8))) :
    (butheLower Q k:ℝ)≤Q*(∑p∈blockPrimes (k+1),(p:ℝ)⁻¹) ∧
    (Q:ℝ)*(∑p∈blockPrimes (k+1),(p:ℝ)⁻¹)≤butheUpper Q k := by
  have k0 : 0<k:=by omega
  have lo:=mul_le_mul_of_nonneg_left (buthe_block_bounds_of_error start error).1 (Nat.cast_nonneg Q)
  have hi:=mul_le_mul_of_nonneg_left (buthe_block_bounds_of_error start error).2 (Nat.cast_nonneg Q)
  have r:=coeff_up (13*Q) (k*2^(k/8)) (by positivity)
  have dL:=floor_div Q k k0
  have dU:=coeff_up Q k k0
  have sL:=floor_div Q (2*k^2) (by positivity)
  have sU:=coeff_up Q (2*k^2) (by positivity)
  have cU:=coeff_up Q (3*k^3) (by positivity)
  have non : 0≤(Q:ℝ)*(∑p∈blockPrimes (k+1),(p:ℝ)⁻¹) := by positivity
  have cast (i : ℤ) : (i.toNat:ℝ)=max (i:ℝ) 0 := by
    calc (i.toNat:ℝ) = ((i.toNat:ℤ):ℝ) := by norm_cast
         _ = _ := by rw [Int.toNat_eq_max];push_cast;rfl
  unfold butheLower butheUpper butheError
  rw [cast,cast]
  push_cast at r sL sU cU
  simp only [Int.cast_sub,Int.cast_add,Int.cast_natCast]
  constructor
  · apply max_le _ non
    simp only [div_eq_mul_inv,mul_inv_rev,one_mul,inv_pow] at lo r sU dL ⊢
    linarith only [lo,r,sU,dL]
  · apply le_trans _ (le_max_left ..)
    simp only [div_eq_mul_inv,mul_inv_rev,one_mul,inv_pow] at hi r sL dU cU ⊢
    linarith only [hi,r,sL,dU,cU]

theorem buthe_rounded (buthe : ButheA8) (Q : ℕ) {k : ℕ}
    (start : 88≤k) (stop : k+1≤248) :
    (butheLower Q k:ℝ)≤Q*(∑p∈blockPrimes (k+1),(p:ℝ)⁻¹) ∧
    (Q:ℝ)*(∑p∈blockPrimes (k+1),(p:ℝ)⁻¹)≤butheUpper Q k :=
  buthe_rounded_of_error Q start (buthe_quarter_error buthe start stop)

end Mass

section Schedule

open Rosser Rosser.Groups DyadicRosserSchedule BlockSieve
open DyadicBlockMachine.Trace (batch_mem)

private theorem sizes : ∀ i : Fin 160,
    let k:=88+i.val
    let x:=2^min 50 (k/4)
    2≤x ∧ butheUpper Q k<Q ∧ hNum x (butheUpper Q k)<Q := by decide +kernel

/-- The 160 analytic prime groups come from one signed Chebyshev estimate
and a directed integer enclosure for the actual Euler factors. -/
theorem correctedButhePacket_sound_of_error {k : ℕ}
    (start : 88≤k) (stop : k+1≤248)
    (error : |D (boundary (k+1))-D (boundary k)|≤13/((k:ℝ)*(2:ℝ)^(k/8))) : (buthePacket k).Sound (blockPrimes (k+1)) := by
  have size:=sizes ⟨k-88,by omega⟩
  dsimp only at size
  rw [show 88+(k-88)=k by omega] at size
  obtain ⟨lo,hi⟩:=buthe_rounded_of_error Q start error
  exact implicit_sound _ (fun _ hp=>(DyadicBlockMachine.mem_block.mp hp).1) size.1
    (fun _ hp=>smallest_in_block hp) lo hi size.2.1 size.2.2

theorem correctedButhePacket_sound (buthe : ButheA8) {k : ℕ}
    (start : 88≤k) (stop : k+1≤248) : (buthePacket k).Sound (blockPrimes (k+1)) :=
  correctedButhePacket_sound_of_error start stop (buthe_quarter_error buthe start stop)

private theorem early_packet_sound {v : ℕ} (hi : v≤248)
    (err : 88 < v → |D (boundary (v-1+1))-D (boundary (v-1))|≤13/(((v-1:ℕ):ℝ)*(2:ℝ)^((v-1)/8))) :
    (packet v).Sound (bucket v) := by
  unfold packet bucket;split_ifs with sm mid
  · exact smallPacket_sound sm
  · exact (show v-1+1=v by omega) ▸ bankPacket_sound (k:=v-1) (by omega) (by omega)
  · exact (show v-1+1=v by omega) ▸ correctedButhePacket_sound_of_error (k:=v-1) (by omega) (by omega) (err (by omega))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem active_small : ∀v:Fin 41,(smallPacket v).ell 1=0 ↔ smallGroup v=[] := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem active_bank : ∀i:Fin 48,
    let k:=40+i.val
    0<(bankBounds (k+1)).1 ∧ 0<(bankPacket k).ell 1 := by decide +kernel

private theorem active_analytic : ∀i:Fin 160,
    let k:=88+i.val
    0<DyadicPrimeMass.butheLower Q k ∧ 0<(buthePacket k).ell 1 := by decide +kernel

/-- The numerical machine skips exactly the empty physical prime groups. -/
private theorem early_skip_iff {v : ℕ} (hi : v≤248)
    (err : 88 < v → |D (boundary (v-1+1))-D (boundary (v-1))|≤13/(((v-1:ℕ):ℝ)*(2:ℝ)^((v-1)/8))) :
    (packet v).ell 1=0 ↔ primes v=[] := by
  have set : primes v=[] ↔ bucket v=∅ := by
    rw [←block_set, List.toFinset_eq_empty_iff]
  rw [set]
  by_cases small : v≤40
  · rw [packet,ite_eq_left small,bucket,ite_eq_left small,←small_set small,List.toFinset_eq_empty_iff]
    exact active_small ⟨v,by omega⟩
  have vs : v-1+1=v:=by omega
  have prove (lo : ℕ) (pos : 0<lo) (lower : (lo:ℝ)≤Q*(∑p∈blockPrimes v,(p:ℝ)⁻¹)) :
      bucket v≠∅ := by
    rw [bucket,ite_eq_right small];intro empty;rw [empty,sum_empty,mul_zero] at lower
    exact (Nat.cast_pos.mpr pos : (0:ℝ)<lo).not_ge lower
  by_cases bank : v≤88
  · have size:=active_bank ⟨v-41,by omega⟩
    dsimp only at size;rw [show 40+(v-41)=v-1 by omega,vs] at size
    have ne:=prove _ size.1 (bank_bounds (by omega) bank).1
    rw [packet,ite_eq_right small,ite_eq_left bank];exact iff_of_false size.2.ne' ne
  · have size:=active_analytic ⟨v-89,by omega⟩
    dsimp only at size;rw [show 88+(v-89)=v-1 by omega] at size
    have m:=(buthe_rounded_of_error Q (k:=v-1) (by omega) (err (by omega))).1
    rw [vs] at m
    have ne:=prove _ size.1 m
    rw [packet,ite_eq_right small,ite_eq_right bank];exact iff_of_false size.2.ne' ne

/-- The stored packets and skip decisions are sound under the corrected
large-endpoint hypotheses. -/
theorem packet_and_skip_of_error (theta : Theta4)
    {v : ℕ} (endp : v ≤ 8192)
    (err : 88 < v → v ≤ 248 →
      |D (boundary (v-1+1))-D (boundary (v-1))|≤13/(((v-1:ℕ):ℝ)*(2:ℝ)^((v-1)/8))) :
    (widePacket v).Sound (bucket v) ∧ ((widePacket v).ell 1=0 ↔ primes v=[]) := by
  by_cases early : v ≤ 248
  · simpa only [widePacket, ite_eq_left early] using
      And.intro (early_packet_sound early (fun lo => err lo early)) (early_skip_iff early (fun lo => err lo early))
  have live := batch_mem outer8192 (i:=v-1) (by omega) (by omega)
  have lower : 248 ≤ v-1 := by omega
  have size := of_decide_eq_true live
  rw [widePacket, ite_eq_right early]
  constructor
  · rw [bucket, ite_eq_right (by omega : ¬ v≤40)]
    exact (show v-1+1=v by omega) ▸ packet_of_usable theta lower live
  · apply iff_of_false size.2.2.2.2.ne'
    intro empty
    have e : blockPrimes v=∅ := by
      have h:=block_set v
      rw [empty,bucket,ite_eq_right (by omega : ¬ v≤40)] at h
      exact h.symm
    have m:=(outer_bounds theta lower).1
    rw [show v-1+1=v by omega,e,sum_empty,mul_zero] at m
    exact (Nat.cast_pos.mpr size.2.1 : (0:ℝ)<(outerBounds (v-1)).1).not_ge m

theorem packet_and_skip (bt : ButheA8) (theta : Theta4)
    {v : ℕ} (endp : v ≤ 8192) :
    (widePacket v).Sound (bucket v) ∧ ((widePacket v).ell 1=0 ↔ primes v=[]) :=
  packet_and_skip_of_error theta endp (fun lo hi => buthe_quarter_error bt (by omega) (by omega))

end Schedule

section Physical

open Rosser Rosser.Groups Rosser.Groups.VectorWords Rosser.Groups.ModelBank
open ScoredSieve ScoredSieve.Model DyadicRosserSchedule
open FiniteSieve.SimdWords

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem plain {z : ℕ} {s : SieveStep} (h : s∈schedule noClip z) (j : ℕ) :
    s.clearLower j=false := by
  induction z with
  | zero=>simp [schedule] at h
  | succ z ih=>
    rcases List.mem_append.mp h with top|rest
    · cases ls : primes (z+1) with
      | nil=>simp [ls,maskedSteps] at top
      | cons p ps=>
        simp only [ls,maskedSteps,List.mem_cons,steps,List.mem_map] at top
        obtain eq|⟨q,_,eq⟩:=top
        · subst s;rfl
        · subst s;rfl
    · exact ih rest

private theorem prior {Z v : ℕ} {w : Words} (h : run Z=some w) (le : v≤Z) :
    run v=some (state v) := by
  change segment spec 0 0 zero Z=some w at h
  rw [←Nat.add_sub_of_le le,segment_append] at h
  cases e : run v with
  | none=>change segment spec 0 0 zero v=none at e;rw [e] at h;contradiction
  | some t=>simp [state,e]

private theorem step {Z v : ℕ} {w : Words} (h : run Z=some w) (lt : v<Z) :
    column (widePacket (v+1)) levels (v+1) (spec.peak (v+1) 0) 0 (state v) true=some (state (v+1)) := by
  have next:=prior h (v:=v+1) (by omega)
  change (run v).bind _=some (state (v+1)) at next
  rw [prior h lt.le] at next
  simpa [zero_add,Parameters.advance,spec] using next

/-- A checked model recurrence bounds both relative errors at every
partial prime threshold, with only the Chebyshev information used by
its own score ranges. -/
theorem physical {Z j : ℕ} {w : Words} (bt : ButheA8) (theta : Theta4)
    (done_ : run Z=some w) (cap : Z≤8192)
    {v : ℕ} (lim : v≤Z) (hj : j<levels) (b : Bool) (x : ℝ) :
    relative (atThreshold v x) b j ≤ frac ((state v).cell levels b j) := by
  have phys (i) (hi : i≤Z) := packet_and_skip bt theta (hi.trans cap)
  have checked (i) (lt : i<Z) (sign) (t) (ht : t<levels) :
      errorFloorFor widePacket levels (i+1) noClip ((state i).cell levels) sign t ≤
        (state (i+1)).cell levels sign t := by
    have sound := (phys (i+1) (Nat.succ_le_of_lt lt)).1
    have next := step done_ lt
    rcases eq_or_ne ((widePacket (i+1)).ell 1) 0 with empty|active
    · have e := column_skip empty next
      simp only [errorFloorFor, ite_eq_left empty, e, le_refl]
    · have h := column_get (b:=sign) sound.base (by omega) active next ht (Or.inl rfl)
      simpa [errorFloorFor,active,noClip] using h
  have full := model_induction_for widePacket (fun i hv => (phys i hv).1)
    (fun i hv => (phys i hv).2) noClip (fun i => (state i).cell levels) checked v lim b j hj
  exact (relative_below _ x (decreasing _ v) (fun _ h => pr h) (fun _ h => plain h) b j).trans full

end Physical
end
end OppermannP2.TailA8Sound
