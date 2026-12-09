import OccupiedSmoothSupport
import SmoothRayMoments
import Batteries.Tactic.OpenPrivate

/-! Apply the universal smooth profiles to actual zero-shift witness
columns. Marked columns are summed by the size of their ordinary part. -/

namespace OppermannP2.OccupiedSmoothEnergy

open Finset Real TentTailCount
open ScoreSievePhysicalAxes (ordinarySet markCoefficient)
open ScoreSievePhysicalPackets (mark)
open ScoreSievePhysical (markedPrimes mem_markedPrimes markWeight markWeight_bounds)
open EulerScoreLaw (law)
open LegendreP2.FullScore (Cell)
open ShiftedTailTransport (witnessedTailColsAt)
open ActualMarkedIdentityBox (guardedEnergy guardedEnergy_le)
open private long_read_at from ShiftedTailTransport
open private quotient_squarefree mark_dvd from OccupiedNarrowBandEnergy
open scoped Classical

noncomputable section

def ordinaryPool (n : ℕ) (A : Finset ℕ) : Finset ℕ :=
  A.biUnion fun m => (m/mark n m).primeFactors

private theorem prime_pool {n : ℕ} {T b : ℝ} {k : Cell} {terminal : ℕ → ℤ} {A : Finset ℕ}
    (height : 1 ≤ logReference n) (bhi : b ≤ 0.467) (large : 3 ≤ cutoff n)
    (choices : ∀ q ∈ ordinarySet (reference n), ∃ w > 0, (terminal q,w) ∈ law q)
    (sub : A ⊆ witnessedTailColsAt n b terminal k false) (Tp : 0 < T)
    (smooth : min ((31/250:ℝ)*logReference n)
        (1.000456*((k.1:ℝ)+k.2+2)*log 2-b*logReference n) ≤ log T) :
    ∀ p ∈ ordinaryPool n A, p.Prime ∧ Odd p ∧ (p:ℝ) ≤ T := by
  intro p hp
  obtain ⟨m,hm,hp⟩ := mem_biUnion.mp hp
  obtain ⟨prime,odd,cap⟩ := OccupiedSmoothSupport.witnessed_factor height bhi large choices (sub hm) hp
  exact ⟨prime,odd,(log_le_log_iff (Nat.cast_pos.mpr prime.pos) Tp).mp (cap.trans smooth)⟩

theorem unmarked {n : ℕ} {b T : ℝ} {terminal : ℕ → ℤ} {k : Cell} {A : Finset ℕ} {j : ℕ}
    (height : 1 ≤ logReference n) (bhi : b ≤ 0.467) (large : 3 ≤ cutoff n)
    (choices : ∀ q ∈ ordinarySet (reference n), ∃ w > 0, (terminal q,w) ∈ law q)
    (sub : A ⊆ witnessedTailColsAt n b terminal k false) (mode : ∀ m ∈ A, mark n m=1)
    (Tlarge : (2:ℝ)^54 ≤ T)
    (smooth : min ((31/250:ℝ)*logReference n)
        (1.000456*((k.1:ℝ)+k.2+2)*log 2-b*logReference n) ≤ log T)
    (low : (j:ℝ)/32*log T ≤ log ((2^k.1:ℕ):ℝ)) :
    4*((2^k.1:ℕ):ℝ)*guardedEnergy n b A ≤ (0.896:ℝ)^2*SmoothProfileTable.squareProfile j := by
  let M := ((2^k.1:ℕ):ℝ)
  have Tp : 0 < T := (by norm_num : (0:ℝ)<2^54).trans_le Tlarge
  have mp : 0 < M := by dsimp [M]; positivity
  have pool := prime_pool height bhi large choices sub Tp smooth
  have supp : SmoothReciprocalEnergy.Supported (ordinaryPool n A) A M := by
    intro m hm
    have data := long_read_at large (mem_inter.mp (sub hm)).1
    obtain ⟨lo,hi⟩ := mem_Ico.mp data.2.2.1
    have factors : m.primeFactors ⊆ ordinaryPool n A := by
      intro q hq
      exact mem_biUnion.mpr ⟨m,hm,by simpa only [mode m hm,Nat.div_one] using hq⟩
    exact ⟨by dsimp [M]; exact_mod_cast lo,by dsimp [M]; exact_mod_cast hi,data.2.2.2.1,data.1.2,factors⟩
  have cap := SmoothRayMoments.ordinary Tlarge (ordinaryPool n A) pool j mp low supp
  have energy := guardedEnergy_le n b A
  have eq (m : ℕ) (hm : m ∈ A) :
      (|markCoefficient (reference n) (mark n m)|/(m:ℝ))^2 = (0.896:ℝ)^2*(1/(m:ℝ)^2) := by
    rw [mode m hm]
    norm_num [markCoefficient,div_pow]
    ring
  rw [sum_congr rfl eq,←mul_sum] at energy
  change 4*M*guardedEnergy n b A ≤ _
  calc
    _ ≤ 4*M*((0.896:ℝ)^2*(∑ m ∈ A,1/(m:ℝ)^2)) := mul_le_mul_of_nonneg_left energy (by positivity)
    _ = (0.896:ℝ)^2*SmoothReciprocalEnergy.energy A M := by
      unfold SmoothReciprocalEnergy.energy
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left cap (sq_nonneg _)

theorem marked_interval {n : ℕ} {b T α β : ℝ} {terminal : ℕ → ℤ} {k : Cell}
    {A : Finset ℕ} {j : ℕ}
    (height : 1 ≤ logReference n) (bhi : b ≤ 0.467) (large : 3 ≤ cutoff n)
    (choices : ∀ q ∈ ordinarySet (reference n), ∃ w > 0, (terminal q,w) ∈ law q)
    (sub : A ⊆ witnessedTailColsAt n b terminal k false) (mode : ∀ m ∈ A, mark n m≠1)
    (Tlarge : (2:ℝ)^54 ≤ T) (cut : 100 ≤ (31/250:ℝ)*logReference n)
    (smooth : min ((31/250:ℝ)*logReference n)
        (1.000456*((k.1:ℝ)+k.2+2)*log 2-b*logReference n) ≤ log T)
    (ordered : α ≤ β) (mesh : (j:ℝ)/32*log T ≤ α)
    (span : ∀ m ∈ A, α ≤ log ((m/mark n m:ℕ):ℝ) ∧ log ((m/mark n m:ℕ):ℝ) ≤ β) :
    let M := ((2^k.1:ℕ):ℝ)
    let C := max ((31/250:ℝ)*logReference n) (log M-β)
    let w := 1-(263/125:ℝ)*C/logReference n
    4*M*guardedEnergy n b A ≤ 2.004*w^2/C *
      (SmoothProfileTable.harmonicProfile j*(1+(β-α)/2)) := by
  intro M C w
  let L := logReference n
  let tag := mark n
  have lp : 0 < L := by linarith only [height]
  have Tp : 0 < T := (by norm_num : (0:ℝ)<2^54).trans_le Tlarge
  have mp : 0 < M := by dsimp [M]; positivity
  have hc : 100 ≤ C := cut.trans (le_max_left ..)
  have pool := prime_pool height bhi large choices sub Tp smooth
  have data (m : ℕ) (hm : m ∈ A) := long_read_at large (mem_inter.mp (sub hm)).1
  have legal (m : ℕ) (hm : m ∈ A) : tag m ∈ markedPrimes L :=
    (mem_insert.mp (data m hm).2.1).resolve_left (mode m hm)
  have ordinary (m : ℕ) (hm : m ∈ A) : Squarefree (m/tag m) :=
    quotient_squarefree n m (data m hm).1.2
  have supp (m : ℕ) (hm : m ∈ A) :
      M ≤ (m:ℝ) ∧ (m:ℝ) ≤ 2*M ∧ (tag m).Prime ∧ tag m ∣ m ∧
        C ≤ log (tag m:ℝ) ∧ |markWeight L (tag m)| ≤ w := by
    obtain ⟨a,b⟩ := mem_Ico.mp (data m hm).2.2.1
    have mlo : M ≤ (m:ℝ) := by dsimp [M]; exact_mod_cast a
    have mhi : (m:ℝ) ≤ 2*M := by dsimp [M]; exact_mod_cast b.le
    obtain ⟨prime,tagLo,_⟩ := mem_markedPrimes.mp (legal m hm)
    have dvd := mark_dvd n m (data m hm).1.2
    have pp : 0 < (tag m:ℝ) := by exact_mod_cast prime.pos
    have ap : 0 < ((m/tag m:ℕ):ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero (ordinary m hm).ne_zero
    have prod : (tag m:ℝ)*((m/tag m:ℕ):ℝ)=m := by exact_mod_cast Nat.mul_div_cancel' dvd
    have logProd : log (tag m:ℝ)+log ((m/tag m:ℕ):ℝ)=log (m:ℝ) := by
      rw [←log_mul pp.ne' ap.ne',prod]
    have upper := (span m hm).2
    have logLow := log_le_log mp mlo
    have plower : C ≤ log (tag m:ℝ) := by
      apply max_le
      · simpa only [log_exp] using log_le_log (exp_pos _) tagLo
      · linarith only [logProd,upper,logLow]
    refine ⟨mlo,mhi,prime,dvd,plower,?_⟩
    rw [abs_of_pos (markWeight_bounds lp (legal m hm)).1]
    change 1-(263/125:ℝ)*log (tag m:ℝ)/L ≤ 1-(263/125:ℝ)*C/L
    exact sub_le_sub_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left plower (by norm_num)) lp.le) _
  have quotient_support : SmoothHarmonicProfile.Supported (ordinaryPool n A)
      (MarkedReciprocalEnergy.quotients A tag) (exp α) (exp β) := by
    intro q hq
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hq
    have d := (supp m hm).2.2.2.1
    have qp : 0 < ((m/tag m:ℕ):ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero (ordinary m hm).ne_zero
    have odd : Odd (m/tag m) := by
      have whole := (data m hm).2.2.2.1
      rw [← Nat.mul_div_cancel' d] at whole
      exact (Nat.odd_mul.mp whole).2
    obtain ⟨lo,hi⟩ := span m hm
    exact ⟨(le_log_iff_exp_le qp).1 lo,(log_le_iff_le_exp qp).1 hi,odd,ordinary m hm,
      fun p hp => mem_biUnion.mpr ⟨m,hm,hp⟩⟩
  have cap := SmoothRayMoments.marked Tlarge mp hc pool tag (markWeight L) supp
    (exp_pos α) (exp_le_exp.mpr ordered) (by simpa only [log_exp] using mesh) quotient_support
  unfold SmoothHarmonicProfile.normalizedWidth at cap
  rw [log_exp, log_exp] at cap
  have energy := guardedEnergy_le n b A
  have eq (m : ℕ) (hm : m ∈ A) :
      (|markCoefficient (reference n) (mark n m)|/(m:ℝ))^2 = (markWeight L (tag m)/(m:ℝ))^2 := by
    rw [markCoefficient,ite_eq_right (mode m hm),abs_neg,abs_of_pos (markWeight_bounds lp (legal m hm)).1]
  rw [sum_congr rfl eq] at energy
  exact (mul_le_mul_of_nonneg_left energy (by positivity : 0 ≤ 4*M)).trans cap

#print axioms unmarked
#print axioms marked_interval

def intervalCost (logX logM logT a b : ℝ) : ℝ :=
  let C := max ((31/250:ℝ)*logX) (logM-b)
  let w := 1-(263/125:ℝ)*C/logX
  (2.004*w^2/C)*(SmoothProfileTable.harmonicProfile ⌊32*a/logT⌋₊*(1+(b-a)/2))

/-- A single partition of the ordinary quotient controls all marked
columns, without enumeration of either physical axis. -/
theorem marked_mesh {n : ℕ} {b T upper : ℝ} {terminal : ℕ → ℤ} {k : Cell}
    {A : Finset ℕ} {bins : ℕ}
    (height : 1 ≤ logReference n) (bhi : b ≤ 0.467) (large : 3 ≤ cutoff n)
    (choices : ∀ q ∈ ordinarySet (reference n), ∃ w > 0, (terminal q,w) ∈ law q)
    (sub : A ⊆ witnessedTailColsAt n b terminal k false) (mode : ∀ m ∈ A, mark n m≠1)
    (Tlarge : (2:ℝ)^54 ≤ T) (cut : 100 ≤ (31/250:ℝ)*logReference n)
    (smooth : min ((31/250:ℝ)*logReference n)
        (1.000456*((k.1:ℝ)+k.2+2)*log 2-b*logReference n) ≤ log T)
    (bp : 0 < bins) (ub : 0 < upper)
    (top : ∀ m ∈ A, log ((m/mark n m:ℕ):ℝ) ≤ upper) :
    let M := ((2^k.1:ℕ):ℝ)
    let step := upper/bins
    4*M*guardedEnergy n b A ≤
      ∑ i ∈ range bins,intervalCost (logReference n) (log M) (log T) (i*step) ((i+1)*step) := by
  intro M step
  have bpR : 0 < (bins:ℝ) := by exact_mod_cast bp
  have sp : 0 < step := div_pos ub bpR
  have lp : 0 < log T := log_pos ((by norm_num : (1:ℝ)<2^54).trans_le Tlarge)
  let index (m : ℕ) := min ⌊log ((m/mark n m:ℕ):ℝ)/step⌋₊ (bins-1)
  let fibre (i : ℕ) := A.filter fun m => index m=i
  have inside (m : ℕ) (_ : m ∈ A) : index m < bins := (min_le_right ..).trans_lt (by omega)
  have span (i : ℕ) (hi : i ∈ range bins) (m : ℕ) (hm : m ∈ fibre i) :
      (i:ℝ)*step ≤ log ((m/mark n m:ℕ):ℝ) ∧ log ((m/mark n m:ℕ):ℝ) ≤ (i+1)*step := by
    obtain ⟨mem, bin⟩ := mem_filter.mp hm
    let z := log ((m/mark n m:ℕ):ℝ)
    have z0 : 0 ≤ z := log_natCast_nonneg _
    have lo : (i:ℝ) ≤ ⌊z/step⌋₊ := by
      have ix : min ⌊z/step⌋₊ (bins-1)=i := bin
      exact_mod_cast ix ▸ min_le_left ⌊z/step⌋₊ (bins-1)
    refine ⟨(le_div_iff₀ sp).mp (lo.trans (Nat.floor_le (div_nonneg z0 sp.le))),?_⟩
    by_cases last : i=bins-1
    · have suc : i+1=bins := by omega
      have mul : ((i:ℝ)+1)*step=upper := by
        dsimp [step]
        rw [show (i:ℝ)+1=(bins:ℝ) by exact_mod_cast suc]
        field_simp
      exact (top m mem).trans_eq mul.symm
    · have ix : min ⌊z/step⌋₊ (bins-1)=i := bin
      have floor : ⌊z/step⌋₊ < i+1 := by omega
      have ceil := (Nat.floor_lt (div_nonneg z0 sp.le)).mp floor
      rw [Nat.cast_add,Nat.cast_one] at ceil
      exact (div_lt_iff₀ sp).1 ceil |>.le
  have in_eq : guardedEnergy n b A = ∑ i ∈ range bins,guardedEnergy n b (fibre i) :=
    (sum_fiberwise_of_maps_to (t:=range bins) (fun m hm => mem_range.mpr (inside m hm))
      (fun m => ‖ShiftedTailTransport.guardedColumnAt n b m/(m:ℂ)‖^2)).symm
  rw [in_eq,mul_sum]
  apply sum_le_sum
  intro i hi
  have a0 : 0 ≤ (i:ℝ)*step := by positivity
  have al : (i:ℝ)*step ≤ (i+1)*step := mul_le_mul_of_nonneg_right (by linarith) sp.le
  have fl := Nat.floor_le (div_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤32) a0) lp.le)
  have mesh : (⌊32*((i:ℝ)*step)/log T⌋₊:ℝ)/32*log T ≤ (i:ℝ)*step := by
    have h := (le_div_iff₀ lp).mp fl
    linarith only [h,show (⌊32*((i:ℝ)*step)/log T⌋₊:ℝ)/32*log T =
      ((⌊32*((i:ℝ)*step)/log T⌋₊:ℝ)*log T)/32 by ring]
  exact marked_interval height bhi large choices (fun _ hm => sub (mem_filter.mp hm).1)
    (fun _ hm => mode _ (mem_filter.mp hm).1) Tlarge cut smooth al mesh (span i hi)

#print axioms marked_mesh

end
end OppermannP2.OccupiedSmoothEnergy
