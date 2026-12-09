import NearMarkedPeel1000
import NearReciprocalPeel1000
import OccupiedSmoothEnergy

/-! Connect the height-1000 profiles to actual physical columns. The
factorization used to estimate their energy does not partition the
long axis of the complete Fourier kernel. -/

namespace OppermannP2.NearActualEnergy1000

open Finset Real TentTailCount
open LegendreP2.FullScore (Cell)
open EulerScoreLaw (law)
open ScoreSievePhysicalAxes (ordinarySet primeWord markCoefficient)
open ScoreSievePhysicalPackets (mark columnWord)
open ScoreSievePhysical (markedPrimes mem_markedPrimes markWeight markWeight_bounds)
open ActualMarkedIdentityBox (guardedEnergy guardedEnergy_le)
open ShiftedTailTransport (witnessedTailColsAt)
open TailHeight (height2 height2_log)
open SmoothProfileRecurrence (profile)
open NearReciprocalPeel1000
open OccupiedSmoothEnergy (ordinaryPool)
open private prime_pool from OccupiedSmoothEnergy
open private long_read_at from ShiftedTailTransport
open private quotient_factors quotient_squarefree mark_dvd from OccupiedNarrowBandEnergy
open scoped Classical

noncomputable section

def smoothEnd (b a : ℝ) : ℝ :=
  max 0.044 (min (31/250) (1.000456*(a+2/1000)-b))

theorem height_floor {n : ℕ} (height : 1000 ≤ height2 n) :
    1000*0.6931471803 ≤ logReference n := by
  have h := mul_le_mul_of_nonneg_right height (log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
  rw [height2_log] at h
  linarith only [h, log_two_gt_d9]

theorem smooth_geometry {n : ℕ} {k : Cell} {a b ell : ℝ} {j : ℕ}
    (height : 1000 ≤ height2 n) (area : (k.1 : ℝ)+k.2 ≤ a*height2 n)
    (long : ell*height2 n ≤ (k.1 : ℝ)) (mesh : (j : ℝ)/32*smoothEnd b a ≤ ell) :
    let L := logReference n
    let T := exp (smoothEnd b a*L)
    (2 : ℝ)^44 ≤ T ∧ 77 ≤ (31/250 : ℝ)*L ∧
      min ((31/250 : ℝ)*L) (1.000456*((k.1 : ℝ)+k.2+2)*log 2-b*L) ≤ log T ∧
      (j : ℝ)/32*log T ≤ log ((2^k.1 : ℕ) : ℝ) := by
  intro L T
  have Llo := height_floor height
  have Lpos : 0 < L := (by norm_num : 0 < (1000*0.6931471803 : ℝ)).trans_le Llo
  have l2 : 0 < log (2 : ℝ) := log_pos (by norm_num)
  have anchor := mul_le_mul_of_nonneg_right height l2.le
  rw [height2_log] at anchor
  have ht : (2 : ℝ)^44 ≤ T := by
    apply (log_le_log_iff (by positivity) (exp_pos _)).mp
    rw [log_pow, log_exp]
    have floor := mul_le_mul_of_nonneg_right
      (le_max_left (0.044 : ℝ) (min (31/250) (1.000456*(a+2/1000)-b))) Lpos.le
    change 44*log (2 : ℝ) ≤ smoothEnd b a*L
    change 0.044*L ≤ smoothEnd b a*L at floor
    linarith only [anchor,floor]
  have cut : (77 : ℝ) ≤ (31/250 : ℝ)*L := by
    change 77 ≤ (31/250 : ℝ)*logReference n
    linarith only [Llo]
  have areaLog := mul_le_mul_of_nonneg_right area l2.le
  rw [mul_assoc, height2_log] at areaLog
  have room : 1.000456*((k.1 : ℝ)+k.2+2)*log 2-b*L ≤
      (1.000456*(a+2/1000)-b)*L := by linarith only [areaLog,anchor]
  have smooth : min ((31/250 : ℝ)*L)
      (1.000456*((k.1 : ℝ)+k.2+2)*log 2-b*L) ≤ log T := by
    rw [log_exp]
    refine (min_le_min le_rfl room).trans ?_
    rw [← min_mul_of_nonneg _ _ Lpos.le]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) Lpos.le
  rw [log_exp,← mul_assoc, Nat.cast_pow,Nat.cast_ofNat,log_pow]
  have longLog := mul_le_mul_of_nonneg_right long l2.le
  rw [mul_assoc,height2_log] at longLog
  refine ⟨ht,cut,?_,(mul_le_mul_of_nonneg_right mesh Lpos.le).trans longLog⟩
  simpa only [T,log_exp] using smooth

theorem plain_energy_of_bound {n : ℕ} {b T B : ℝ} {terminal : ℕ → ℤ} {k : Cell}
    {A : Finset ℕ} {j : ℕ} (height : 1 ≤ logReference n) (bhi : b ≤ 0.467)
    (large : 3 ≤ cutoff n)
    (choices : ∀ q ∈ ordinarySet (reference n), ∃ w > 0, (terminal q,w) ∈ law q)
    (sub : A ⊆ witnessedTailColsAt n b terminal k false) (plain : ∀ m ∈ A, mark n m = 1)
    (Tp : 0 < T)
    (smooth : min ((31/250 : ℝ)*logReference n)
      (1.000456*((k.1 : ℝ)+k.2+2)*log 2-b*logReference n) ≤ log T)
    (mesh : (j : ℝ)/32*log T ≤ log ((2^k.1 : ℕ) : ℝ))
    (bound : ∀ (P : Finset ℕ), (∀ q∈P,q.Prime ∧ Odd q ∧ (q:ℝ) ≤ T) →
      SmoothReciprocalEnergy.BoxBound P T 32 j B) :
    4*((2^k.1 : ℕ) : ℝ)*guardedEnergy n b A ≤ (0.896 : ℝ)^2*B := by
  let M := ((2^k.1 : ℕ) : ℝ)
  have Mp : 0 < M := by unfold M; positivity
  have pool := prime_pool height bhi large choices sub Tp smooth
  have data : SmoothReciprocalEnergy.Supported (ordinaryPool n A) A M := by
    intro m hm
    have read := long_read_at large (mem_inter.mp (sub hm)).1
    obtain ⟨lo, hi⟩ := mem_Ico.mp read.2.2.1
    refine ⟨by dsimp [M]; exact_mod_cast lo, by dsimp [M]; exact_mod_cast hi,
      read.2.2.2.1, read.1.2, ?_⟩
    intro q hq
    exact mem_biUnion.mpr ⟨m,hm,by simpa only [plain m hm,Nat.div_one] using hq⟩
  have energy := guardedEnergy_le n b A
  have weight (m : ℕ) (hm : m ∈ A) :
      (|markCoefficient (reference n) (mark n m)|/(m : ℝ))^2 =
        (0.896 : ℝ)^2*(1/(m : ℝ)^2) := by
    rw [plain m hm]
    norm_num [markCoefficient,div_pow]
    ring
  rw [sum_congr rfl weight,← mul_sum] at energy
  calc
    _ ≤ 4*M*((0.896 : ℝ)^2*(∑ m ∈ A,1/(m : ℝ)^2)) :=
      mul_le_mul_of_nonneg_left energy (by positivity)
    _ = (0.896 : ℝ)^2*SmoothReciprocalEnergy.energy A M := by
      unfold SmoothReciprocalEnergy.energy
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (bound _ pool Mp mesh data) (sq_nonneg _)

theorem plain_energy {n : ℕ} {b T : ℝ} {terminal : ℕ → ℤ} {k : Cell}
    {A : Finset ℕ} {j : ℕ} (height : 1 ≤ logReference n) (bhi : b ≤ 0.467)
    (large : 3 ≤ cutoff n)
    (choices : ∀ q ∈ ordinarySet (reference n), ∃ w > 0, (terminal q,w) ∈ law q)
    (sub : A ⊆ witnessedTailColsAt n b terminal k false) (plain : ∀ m ∈ A, mark n m = 1)
    (ht : (2 : ℝ)^44 ≤ T)
    (smooth : min ((31/250 : ℝ)*logReference n)
      (1.000456*((k.1 : ℝ)+k.2+2)*log 2-b*logReference n) ≤ log T)
    (mesh : (j : ℝ)/32*log T ≤ log ((2^k.1 : ℕ) : ℝ)) :
    4*((2^k.1 : ℕ) : ℝ)*guardedEnergy n b A ≤ (0.896 : ℝ)^2*profile square44 j :=
  plain_energy_of_bound height bhi large choices sub plain ((by norm_num : (0:ℝ)<2^44).trans_le ht)
    smooth mesh (fun P primes => square_at44 ht P primes j)

theorem marked_energy {n : ℕ} {b C B : ℝ} {terminal : ℕ → ℤ} {k : Cell}
    {A : Finset ℕ} (height : 0 < logReference n) (large : 3 ≤ cutoff n) (hc : 77 ≤ C)
    (sub : A ⊆ witnessedTailColsAt n b terminal k false) (marked : ∀ m ∈ A, mark n m ≠ 1)
    (tagLow : ∀ m ∈ A, C ≤ log (mark n m : ℝ))
    (mass : (∑ u ∈ MarkedReciprocalEnergy.quotients A (mark n),1/(u : ℝ)) ≤ B) :
    let L := logReference n
    let w := 1-(263/125 : ℝ)*C/L
    4*((2^k.1 : ℕ) : ℝ)*guardedEnergy n b A ≤ (2.004*w^2/C)*B := by
  intro L w
  let M := ((2^k.1 : ℕ) : ℝ)
  have Mp : 0 < M := by unfold M; positivity
  have read (m : ℕ) (hm : m ∈ A) := long_read_at large (mem_inter.mp (sub hm)).1
  have legal (m : ℕ) (hm : m ∈ A) : mark n m ∈ markedPrimes L :=
    (mem_insert.mp (read m hm).2.1).resolve_left (marked m hm)
  have support (m : ℕ) (hm : m ∈ A) :
      M ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2*M ∧ (mark n m).Prime ∧ mark n m ∣ m ∧
        C ≤ log (mark n m : ℝ) ∧ |markWeight L (mark n m)| ≤ w := by
    obtain ⟨low,high⟩ := mem_Ico.mp (read m hm).2.2.1
    refine ⟨by dsimp [M]; exact_mod_cast low, by dsimp [M]; exact_mod_cast high.le,
      (mem_markedPrimes.mp (legal m hm)).1, mark_dvd n m (read m hm).1.2, tagLow m hm, ?_⟩
    rw [abs_of_pos (markWeight_bounds height (legal m hm)).1]
    change 1-(263/125 : ℝ)*log (mark n m : ℝ)/L ≤ 1-(263/125 : ℝ)*C/L
    exact sub_le_sub_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (tagLow m hm) (by norm_num)) height.le) _
  have cap := marked_mass_bound Mp hc CompactThetaCount.theta4 (mark n) (markWeight L) support mass
  have energy := guardedEnergy_le n b A
  have weight (m : ℕ) (hm : m ∈ A) :
      (|markCoefficient (reference n) (mark n m)|/(m : ℝ))^2 =
        (markWeight L (mark n m)/(m : ℝ))^2 := by
    rw [markCoefficient,ite_eq_right (marked m hm),abs_neg,
      abs_of_pos (markWeight_bounds height (legal m hm)).1]
  rw [sum_congr rfl weight] at energy
  exact (mul_le_mul_of_nonneg_left energy (by positivity : 0 ≤ 4*M)).trans cap

#print axioms smooth_geometry
#print axioms plain_energy
#print axioms plain_energy_of_bound
#print axioms marked_energy

end
end OppermannP2.NearActualEnergy1000
