import NarrowBandEnergy
import ShiftedIdentityGroup
import ActualMarkedIdentityBox
import Batteries.Tactic.OpenPrivate

namespace OppermannP2.OccupiedNarrowBandEnergy

open Finset Real
open TentTailCount (reference logReference cutoff)
open LegendreP2.FullScore (Cell)
open LegendreP2.DyadicPrimeMass (Theta4)
open EulerScoreLaw (law delta)
open ScoreSievePhysicalAxes (allMarks ordinarySet markCoefficient product)
open ScoreSievePhysicalPackets (columnWord mark)
open ScoreSievePhysical (markWeight mem_markedPrimes)
open HeadTailPairDensity (primeBand mem_primeBand)
open ShiftedTailTransport (witnessedTailColsAt tailColsAt tailRowsAt)
open ActualMarkedIdentityBox (guardedEnergy guardedEnergy_le)
open NarrowBandEnergy (factorialMoment)
open private long_read_at short_read_at from ShiftedTailTransport

noncomputable section

def gap (n : ℕ) (b : ℝ) : ℝ := (ScoreSieveDyadicBudget.gross-b)*logReference n

def deficit (n : ℕ) (b : ℝ) (j : ℕ) : ℝ := 3*gap n b/2-log ((2^j:ℕ):ℝ)

def upperLog (n : ℕ) (b : ℝ) (j : ℕ) : ℝ := gap n b/2+deficit n b j

def band (n : ℕ) (b : ℝ) (j : ℕ) : Finset ℕ :=
  primeBand (gap n b/2-deficit n b j-delta) (upperLog n b j)

theorem upper_log (n : ℕ) (b : ℝ) (j : ℕ) :
    ∀ p ∈ band n b j, log (p:ℝ) ≤ upperLog n b j := by
  intro p hp
  obtain ⟨pprime,_,bound⟩ := mem_primeBand.mp hp
  exact (log_le_log (Nat.cast_pos.mpr pprime.pos) bound).trans_eq (log_exp _)

/-- Keep the logarithm of the ratio of the two log-endpoints. Inclusive
support pays an endpoint only if that endpoint is an actual prime. -/
theorem band_harmonic {a b : ℝ} (theta : Theta4) (a4 : 4 ≤ a) (le : a ≤ b) :
    NarrowBandEnergy.harmonic (primeBand a b) ≤
      log (b/a)+ExplicitPrimeEstimates.reciprocalRadius a+exp (-a) := by
  let P := primeBand a b
  let left := ⌊exp a⌋₊
  let right := ⌊exp b⌋₊
  let S := (Ioc left right).filter Nat.Prime
  have left_le : left ≤ right := Nat.floor_mono (exp_le_exp.mpr le)
  have sub : P.erase left ⊆ S := by
    intro p hp
    obtain ⟨ne,mem⟩ := mem_erase.mp hp
    obtain ⟨pp,low,high⟩ := mem_primeBand.mp mem
    exact mem_filter.mpr ⟨mem_Ioc.mpr
      ⟨lt_of_le_of_ne (Nat.floor_le_of_le low) ne.symm,Nat.le_floor high⟩,pp⟩
  have series := LegendreP2.PrimeMass.bin_eq left_le
  change (∑ p ∈ S, (1:ℝ)/p) = _ at series
  have strict : NarrowBandEnergy.harmonic (P.erase left) ≤
      LegendreP2.Cutpoints.cumulative right-LegendreP2.Cutpoints.cumulative left := by
    unfold NarrowBandEnergy.harmonic
    rw [←series]
    exact sum_le_sum_of_subset_of_nonneg sub (fun p _ _ => by positivity)
  have inclusive : NarrowBandEnergy.harmonic P ≤ NarrowBandEnergy.harmonic (P.erase left)+exp (-a) := by
    by_cases hit : left∈P
    · have lower := (mem_primeBand.mp hit).2.1
      have endpoint := one_div_le_one_div_of_le (exp_pos a) lower
      rw [show 1/exp a = exp (-a) by rw [one_div,exp_neg]] at endpoint
      unfold NarrowBandEnergy.harmonic
      rw [←sum_erase_add P (fun p => (1:ℝ)/p) hit]
      simpa only [one_div] using add_le_add le_rfl endpoint
    · rw [erase_eq_of_notMem hit]
      exact le_add_of_nonneg_right (exp_nonneg _)
  have a0 : 0 < a := by linarith only [a4]
  have b0 := a0.trans_le le
  have a2 : 2 ≤ exp a := by linarith only [a4,add_one_le_exp a]
  have enclosure := ExplicitPrimeEstimates.reciprocal_difference theta a2
    (by simpa only [log_exp] using a4) (exp_le_exp.mpr le)
  have high := (abs_le.mp enclosure).2
  simp only [LegendreP2.DusartReduction.D,log_exp] at high
  rw [log_div b0.ne' a0.ne']
  linarith only [inclusive,strict,high]

theorem band_harmonic_frozen {a₀ a b R : ℝ} (theta : Theta4) (a4 : 4 ≤ a₀)
    (lower : a₀ ≤ a) (ab : a ≤ b) (ratio : b/a ≤ R) :
    NarrowBandEnergy.harmonic (primeBand a b) ≤
      log R+ExplicitPrimeEstimates.reciprocalRadius a₀+exp (-a₀) := by
  have a₀p : 0 < a₀ := by linarith only [a4]
  have ap := a₀p.trans_le lower
  have logCap := log_le_log (div_pos (ap.trans_le ab) ap) ratio
  have error := ExplicitPrimeEstimates.reciprocalRadius_antitone a₀p lower
  have edge := exp_le_exp.mpr (neg_le_neg lower)
  exact (band_harmonic theta (a4.trans lower) ab).trans
    (add_le_add (add_le_add logCap error) edge)

private theorem mark_dvd (n m : ℕ) (sf : Squarefree m) : mark n m∣m := by
  exact (prod_dvd_prod_of_subset (m.primeFactors \ ordinarySet (reference n))
    m.primeFactors id sdiff_subset).trans (dvd_of_eq (Nat.prod_primeFactors_of_squarefree sf))

private theorem quotient_factors (n m : ℕ) (sf : Squarefree m) :
    (m/mark n m).primeFactors = m.primeFactors ∩ ordinarySet (reference n) := by
  let blocked := m.primeFactors \ ordinarySet (reference n)
  have diff : m.primeFactors \ blocked = m.primeFactors ∩ ordinarySet (reference n) := by
    ext p
    simp only [blocked,mem_sdiff,mem_inter]
    tauto
  have prod := Nat.prod_primeFactors_sdiff_of_squarefree sf (t:=blocked) sdiff_subset
  change (∏ p∈m.primeFactors \ blocked,p) = m/mark n m at prod
  rw [←prod,diff]
  exact Nat.primeFactors_prod fun p hp => Nat.prime_of_mem_primeFactors (mem_inter.mp hp).1

private theorem quotient_squarefree (n m : ℕ) (sf : Squarefree m) :
    Squarefree (m/mark n m) := sf.squarefree_of_dvd (Nat.div_dvd_of_dvd (mark_dvd n m sf))

private theorem quotient_card_pos {n m : ℕ} (sf : Squarefree m) (word : columnWord n m ≠ []) :
    0 < (m/mark n m).primeFactors.card := by
  by_contra! bad
  have zero : (m/mark n m).primeFactors.card=0 := by omega
  have empty := card_eq_zero.mp zero
  rw [quotient_factors n m sf] at empty
  exact word (by rw [columnWord,empty,Finset.sort_empty])

/-- Arbitrary subsets of the actual witness columns inherit a
squarefree quotient supported on one and the same near-extremal band. -/
theorem physical_band {n m : ℕ} {b : ℝ} {terminal : ℕ → ℤ} {k : Cell}
    (height : 1 ≤ logReference n) (bhi : b ≤ 0.467) (large : 3 ≤ cutoff n)
    (choices : ∀ q∈ordinarySet (reference n),∃ w>0,(terminal q,w)∈law q)
    (top : exp ((31/250:ℝ)*logReference n) < ((2^k.2:ℕ):ℝ))
    (hm : m ∈ witnessedTailColsAt n b terminal k false) :
    let M := (2^k.1:ℕ)
    let a := m/mark n m
    Squarefree m ∧ mark n m ∈ allMarks (reference n) ∧
      M ≤ m ∧ m ≤ 2*M ∧ mark n m∣m ∧ Squarefree a ∧
      a.primeFactors ⊆ band n b k.2 ∧ 1 ≤ a.primeFactors.card := by
  intro M a
  obtain ⟨ok,legal,dyad,_,word⟩ := long_read_at large (mem_inter.mp hm).1
  have sf := ok.2
  obtain ⟨left,right⟩ := mem_Ico.mp dyad
  have ordinary : a.primeFactors ⊆ band n b k.2 := by
    intro p hp
    have h : p ∈ m.primeFactors ∩ ordinarySet (reference n) := by
      rwa [←quotient_factors n m sf]
    exact ShiftedIdentityGroup.witnessed_long_factors_in_band_at height bhi large choices top (mem_inter.mp hm).2 h
  refine ⟨sf,legal,left,right.le,mark_dvd n m sf,quotient_squarefree n m sf,ordinary,?_⟩
  have nonempty : columnWord n m ≠ [] := word.resolve_left (by decide)
  exact quotient_card_pos sf nonempty

theorem unmarked_bound {n : ℕ} {b I : ℝ} {terminal : ℕ → ℤ} {k : Cell}
    (height : 1 ≤ logReference n) (bhi : b ≤ 0.467) (large : 3 ≤ cutoff n)
    (choices : ∀ q∈ordinarySet (reference n),∃ w>0,(terminal q,w)∈law q)
    (top : exp ((31/250:ℝ)*logReference n) < ((2^k.2:ℕ):ℝ))
    (A : Finset ℕ) (sub : A ⊆ witnessedTailColsAt n b terminal k false)
    (unmarked : ∀ m∈A,mark n m=1)
    (low : I ≤ log ((2^k.1:ℕ):ℝ)) (tp : 0 < upperLog n b k.2) :
    let P := band n b k.2
    let R := Icc ⌈I/upperLog n b k.2⌉₊ P.card
    4*((2^k.1:ℕ):ℝ)*guardedEnergy n b A ≤ 4*(0.896:ℝ)^2*∑ r∈R,factorialMoment P r := by
  intro P R
  let M : ℝ := (2^k.1:ℕ)
  have data (m) (hm : m∈A) := physical_band height bhi large choices top (sub hm)
  have sqf (m) (hm : m∈A) : Squarefree m := (data m hm).1
  have fits (m) (hm : m∈A) : M ≤ (m:ℝ) := by unfold M; exact_mod_cast (data m hm).2.2.1
  have ordinary (m) (hm : m∈A) : m.primeFactors ⊆ P := by
    have h := (data m hm).2.2.2.2.2.2.1
    simpa only [unmarked m hm,Nat.div_one] using h
  have ranks (m) (hm : m∈A) : m.primeFactors.card∈R := by
    have logm := log_le_log (show 0 < M by positivity) (fits m hm)
    have cap := NarrowBandEnergy.log_upper_by_rank (sqf m hm) (ordinary m hm) (upper_log n b k.2)
    exact mem_Icc.mpr ⟨Nat.ceil_le.mpr ((div_le_iff₀ tp).mpr (low.trans (logm.trans cap))),
      card_le_card (ordinary m hm)⟩
  have energy := guardedEnergy_le n b A
  have exact_weight (m) (hm : m∈A) : (|markCoefficient (reference n) (mark n m)|/(m:ℝ))^2 =
      (0.896:ℝ)^2*(1/(m:ℝ)^2) := by
    rw [unmarked m hm]
    norm_num [markCoefficient,div_pow]
    ring
  rw [sum_congr rfl exact_weight,←mul_sum] at energy
  have plain := NarrowBandEnergy.unmarked_energy P A R fits sqf ordinary ranks
  change 4*M*guardedEnergy n b A ≤ _
  calc
    _ ≤ 4*M*((0.896:ℝ)^2*(∑ m∈A,1/(m:ℝ)^2)) := mul_le_mul_of_nonneg_left energy (by positivity)
    _ = (0.896:ℝ)^2*(4*M*(∑ m∈A,1/(m:ℝ)^2)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left plain (by positivity : 0 ≤ (0.896:ℝ)^2)).trans_eq (by ring)

def markFloor (n : ℕ) (b I : ℝ) (j r : ℕ) : ℝ :=
  max ((31/250:ℝ)*logReference n) (I-(r:ℝ)*upperLog n b j)

def weightCeiling (n : ℕ) (C : ℝ) : ℝ := 1-(263/125:ℝ)*C/logReference n

/-- Normalize the marked physical energy without replacing the mark
by its globally largest weight. -/
theorem marked_bound {n : ℕ} {b I : ℝ} {terminal : ℕ → ℤ} {k : Cell}
    (theta : Theta4) (height : 1 ≤ logReference n)
    (cut : 100 ≤ (31/250:ℝ)*logReference n) (bhi : b ≤ 0.467) (large : 3 ≤ cutoff n)
    (choices : ∀ q∈ordinarySet (reference n),∃ w>0,(terminal q,w)∈law q)
    (top : exp ((31/250:ℝ)*logReference n) < ((2^k.2:ℕ):ℝ))
    (A : Finset ℕ) (sub : A ⊆ witnessedTailColsAt n b terminal k false)
    (marked : ∀ m∈A,mark n m≠1)
    (low : I ≤ log ((2^k.1:ℕ):ℝ)) :
    let P := band n b k.2
    let C := markFloor n b I k.2
    4*((2^k.1:ℕ):ℝ)*guardedEnergy n b A ≤
      ∑ r∈Icc 1 P.card, (2.004*(weightCeiling n (C r))^2/C r)*factorialMoment P r := by
  intro P C
  let L := logReference n
  let M : ℝ := (2^k.1:ℕ)
  let W (r : ℕ) := weightCeiling n (C r)
  let tag := mark n
  have lpos : 0 < L := by linarith only [height]
  have data (m) (hm : m∈A) := physical_band height bhi large choices top (sub hm)
  have legal (m) (hm : m∈A) : tag m ∈ ScoreSievePhysical.markedPrimes L :=
    (mem_insert.mp (data m hm).2.1).resolve_left (marked m hm)
  have sf (m) (hm : m∈A) : Squarefree (m/tag m) := (data m hm).2.2.2.2.2.1
  have factors (m) (hm : m∈A) : (m/tag m).primeFactors ⊆ P := (data m hm).2.2.2.2.2.2.1
  have ranks (m) (hm : m∈A) : (m/tag m).primeFactors.card ∈ Icc 1 P.card :=
    mem_Icc.mpr ⟨(data m hm).2.2.2.2.2.2.2,card_le_card (factors m hm)⟩
  have boxes (m) (hm : m∈A) : M ≤ (m:ℝ) ∧ (m:ℝ) ≤ 2*M ∧ (tag m).Prime ∧ tag m∣m := by
    have d := data m hm
    exact ⟨by unfold M; exact_mod_cast d.2.2.1,by unfold M; exact_mod_cast d.2.2.2.1,
      (mem_markedPrimes.mp (legal m hm)).1,
      d.2.2.2.2.1⟩
  have bounds (m) (hm : m∈A) :
      let r := (m/tag m).primeFactors.card
      C r ≤ log (tag m:ℝ) ∧ |markWeight L (tag m)| ≤ W r := by
    intro r
    obtain ⟨prime,cutoff,_⟩ := mem_markedPrimes.mp (legal m hm)
    have subCut := log_le_log (exp_pos _) cutoff
    rw [log_exp] at subCut
    have ppos : 0 < (tag m:ℝ) := Nat.cast_pos.mpr prime.pos
    have mpos : 0 < (m:ℝ) := lt_of_lt_of_le (by positivity : 0 < M) (boxes m hm).1
    have apos : 0 < ((m/tag m:ℕ):ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero (sf m hm).ne_zero)
    have prod : (tag m:ℝ)*((m/tag m:ℕ):ℝ) = m := by
      exact_mod_cast Nat.mul_div_cancel' (boxes m hm).2.2.2
    have add : log (tag m:ℝ)+log ((m/tag m:ℕ):ℝ)=log (m:ℝ) := by
      rw [←log_mul ppos.ne' apos.ne',prod]
    have logm := log_le_log (show 0 < M by positivity) (boxes m hm).1
    have up := NarrowBandEnergy.log_upper_by_rank (sf m hm) (factors m hm) (upper_log n b k.2)
    have c : C r ≤ log (tag m:ℝ) := by
      apply max_le subCut
      change I-((m/tag m).primeFactors.card:ℝ)*upperLog n b k.2 ≤ _
      linarith only [low,logm,add,up]
    refine ⟨c,?_⟩
    rw [abs_of_pos (ScoreSievePhysical.markWeight_bounds lpos (legal m hm)).1]
    change 1-(263/125:ℝ)*log (tag m:ℝ)/L ≤ 1-(263/125:ℝ)*C r/L
    have cmp := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left c (by norm_num : (0:ℝ) ≤ 263/125)) lpos.le
    exact sub_le_sub_left cmp _
  have core := NarrowBandEnergy.marked_energy P A (Icc 1 P.card) (show 0 < M by positivity)
    theta tag (markWeight L) C W (fun r _ => cut.trans (le_max_left _ _)) boxes sf factors ranks bounds
  have cap := guardedEnergy_le n b A
  have same (m) (hm : m∈A) : (|markCoefficient (reference n) (mark n m)|/(m:ℝ))^2 =
      (markWeight L (tag m)/(m:ℝ))^2 := by
    rw [markCoefficient,ite_eq_right (marked m hm),abs_neg,
      abs_of_pos (ScoreSievePhysical.markWeight_bounds lpos (legal m hm)).1]
  rw [sum_congr rfl same] at cap
  exact (mul_le_mul_of_nonneg_left cap (by positivity : 0 ≤ 4*M)).trans core

def modeColumns (n : ℕ) (b : ℝ) (terminal : ℕ → ℤ) (k : Cell) (mode : Bool) : Finset ℕ :=
  (witnessedTailColsAt n b terminal k false).filter fun c => (ShiftedTailTransport.label n c).1=mode

def plainNorm (n : ℕ) (b I : ℝ) (j : ℕ) : ℝ :=
  let P := band n b j
  4*(0.896:ℝ)^2*∑ r ∈ Icc ⌈I/upperLog n b j⌉₊ P.card,factorialMoment P r

def markedNorm (n : ℕ) (b I : ℝ) (j : ℕ) : ℝ :=
  let P := band n b j
  let C := markFloor n b I j
  ∑ r ∈ Icc 1 P.card,(2.004*(weightCeiling n (C r))^2/C r)*factorialMoment P r

theorem mode_bounds {n : ℕ} {b I : ℝ} {terminal : ℕ → ℤ} {k : Cell}
    (theta : Theta4) (height : 1 ≤ logReference n)
    (cut : 100 ≤ (31/250:ℝ)*logReference n) (bhi : b ≤ 0.467) (large : 3 ≤ cutoff n)
    (choices : ∀ q∈ordinarySet (reference n),∃ w>0,(terminal q,w)∈law q)
    (top : exp ((31/250:ℝ)*logReference n) < ((2^k.2:ℕ):ℝ))
    (low : I ≤ log ((2^k.1:ℕ):ℝ)) (tp : 0 < upperLog n b k.2) :
    let M := ((2^k.1:ℕ):ℝ)
    4*M*guardedEnergy n b (modeColumns n b terminal k false) ≤ plainNorm n b I k.2 ∧
      4*M*guardedEnergy n b (modeColumns n b terminal k true) ≤ markedNorm n b I k.2 := by
  intro M
  have sub (mode : Bool) : modeColumns n b terminal k mode ⊆ witnessedTailColsAt n b terminal k false :=
    filter_subset _ _
  have check (mode : Bool) (m : ℕ) (hm : m ∈ modeColumns n b terminal k mode) :
      decide (mark n m ≠ 1) = mode := (mem_filter.mp hm).2
  have unmarked (m : ℕ) (hm : m ∈ modeColumns n b terminal k false) :
      mark n m=1 := by simpa using check false m hm
  have marked (m : ℕ) (hm : m ∈ modeColumns n b terminal k true) :
      mark n m≠1 := by simpa using check true m hm
  exact ⟨unmarked_bound height bhi large choices top _ (sub false) unmarked low tp,
    marked_bound theta height cut bhi large choices top _ (sub true) marked low⟩

def shortDensity (n : ℕ) (b : ℝ) (j : ℕ) : ℝ :=
  min (1/2) ((NarrowBandEnergy.harmonic (band n b j))^2)

theorem shortDensity_nonneg (n : ℕ) (b : ℝ) (j : ℕ) : 0 ≤ shortDensity n b j := by
  unfold shortDensity
  exact le_min (by norm_num) (sq_nonneg _)

/-- The short row must contain two distinct primes in the same band
controlling the ordinary part of every long column. -/
theorem short_density {n : ℕ} {b : ℝ} {terminal : ℕ → ℤ} {k : Cell}
    (height : 1 ≤ logReference n) (bhi : b ≤ 0.467) (large : 3 ≤ cutoff n) (jp : 0 < k.2)
    (choices : ∀ q∈ordinarySet (reference n),∃ w>0,(terminal q,w)∈law q)
    (top : exp ((31/250:ℝ)*logReference n) < ((2^k.2:ℕ):ℝ)) :
    ((tailRowsAt n b terminal k).card:ℝ) ≤ shortDensity n b k.2 * (2^k.2:ℕ) := by
  let N : ℕ := 2^k.2
  let S := tailRowsAt n b terminal k
  let P := band n b k.2
  have info (m : ℕ) (hm : m∈S) := short_read_at large hm
  have pair : HeadTailPairDensity.PairSupport P S := by
    intro m hm
    have left : (N:ℝ) ≤ m := by unfold N; exact_mod_cast (mem_Ico.mp (info m hm).2.1).1
    obtain ⟨w,hw,rfl⟩ := mem_image.mp (mem_filter.mp hm).1
    obtain ⟨inside,_⟩ := mem_filter.mp hw
    obtain ⟨a,ha,rfl⟩ := mem_image.mp inside
    exact OccupiedWindowDensity.pair_above_cutoff_at height bhi choices ha top left
  have bandCount := HeadTailPairDensity.card_of_pair S P (by positivity : 0 ≤ (N:ℝ))
    (fun m hm => ⟨(info m hm).1.1,by unfold N; exact_mod_cast (mem_Ico.mp (info m hm).2.1).2⟩) pair
  have oddCount := ImprovedFrequencyDiagonal.odd_box_multiples (d:=1) S
    (fun m hm => ⟨(mem_Ico.mp (info m hm).2.1).1,(mem_Ico.mp (info m hm).2.1).2,(info m hm).2.2.1⟩)
  simp only [one_dvd,filter_true,mul_one] at oddCount
  have even : Even N := by
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero jp.ne'
    refine ⟨2^j,?_⟩
    dsimp [N]
    rw [hj,pow_succ]
    ring
  have half : 2*S.card ≤ N := by
    obtain ⟨j,hj⟩ := even
    have npos : 0 < N := by unfold N; positivity
    omega
  have hhalf : (2:ℝ)*S.card ≤ N := by exact_mod_cast half
  unfold shortDensity
  rw [min_mul_of_nonneg _ _ (by positivity)]
  apply le_min
  · change (S.card:ℝ) ≤ (1/2)*(N:ℝ)
    linarith only [hhalf]
  · change (S.card:ℝ) ≤ NarrowBandEnergy.harmonic P^2*(N:ℝ)
    simpa [HeadTailPairDensity.mass,NarrowBandEnergy.harmonic,one_div,mul_comm] using bandCount

set_option maxHeartbeats 600000 in
/-- The genuine positive-side box retains its two-prime short density
and may use both narrow-band moments before the comparison fee. -/
theorem identity_box {n A B s : ℕ} {b I rho : ℝ} {terminal : ℕ → ℤ} {k : Cell}
    (theta : Theta4) (height : 846 ≤ logReference n)
    (cut : 100 ≤ (31/250:ℝ)*logReference n) (bhi : b ≤ 0.467) (large : 3 ≤ cutoff n)
    (hn : 2 ≤ n) (ha : n^2 ≤ A) (hab : A ≤ B) (hb : B ≤ n^2+2*n) (wide : 2 ≤ B-A)
    (li : 0 < k.1) (si : 4 ≤ k.2)
    (choices : ∀ p∈ordinarySet (reference n),∃ w>0,(terminal p,w)∈law p)
    (top : exp ((31/250:ℝ)*logReference n) < ((2^k.2:ℕ):ℝ))
    (degree : log ((2^k.1:ℕ):ℝ)+log ((2^k.2:ℕ):ℝ) ≤ (11/20:ℝ)*logReference n)
    (low : I ≤ log ((2^k.1:ℕ):ℝ)) (tp : 0 < upperLog n b k.2)
    (density : ((ShiftedTailTransport.tailRowsAt n b terminal k).card:ℝ) ≤ rho*(2^k.2:ℕ))
    (rho0 : 0 ≤ rho) (C : ShiftedTailTransport.Cuts n false) :
    let rows := ShiftedTailTransport.tailRowsAt n b terminal k
    let cols := witnessedTailColsAt n b terminal k false
    let M := ((2^k.1:ℕ):ℝ)
    let J := HeadTailBoxKernel.tailFee 1
      (ScoreSieveWordMasks.comparisonCost (ShiftedTailTransport.comparisonAddressSize n))
    let T := ShiftedIdentityTensor.weightedEnergyPrice (2^(k.1-1)) (2^k.2) (reference n)
      (halfRadius (B-A):ℝ) rho (1/(4*M))
    |ShiftedTailTransport.foldGroupOn n A B s b terminal C 1 rows cols| ≤
      (J*T)*(sqrt 2*(sqrt (plainNorm n b I k.2)+sqrt (markedNorm n b I k.2))) := by
  intro rows cols M J T
  let r := (halfRadius (B-A):ℝ)
  let P := (2^(k.1-1):ℕ)
  let N := (2^k.2:ℕ)
  let T₁ := ShiftedIdentityTensor.weightedEnergyPrice P N (reference n) r rho 1
  let E (mode : Bool) := guardedEnergy n b (modeColumns n b terminal k mode)
  have mp : 0 < M := by unfold M; positivity
  have T0 : 0 ≤ T := WeightedOddEnergyTensor.price_nonneg P N (Nat.cast_nonneg _) rho0
  have J0 : 0 ≤ J := by
    have size : 1 ≤ ShiftedTailTransport.comparisonAddressSize n :=
      (by norm_num : (1:ℝ) ≤ 1000000).trans (le_max_right _ _)
    have Jcap : 0 ≤ ScoreSieveWordMasks.comparisonCost (ShiftedTailTransport.comparisonAddressSize n) := by
      unfold ScoreSieveWordMasks.comparisonCost
      linarith only [log_nonneg size]
    unfold J HeadTailBoxKernel.tailFee
    positivity
  have scale : T₁ = sqrt (4*M)*T := by
    have h := WeightedOddEnergyTensor.price_scale P N (reference n) r rho (1/(4*M)) (c:=4*M)
      (by positivity)
    rw [show 4*M*(1/(4*M))=1 by field_simp] at h
    exact h
  have raw := ActualMarkedIdentityBox.witnessed_identity_bound (s:=s) theta height large hn ha hab hb wide li si
    choices degree density rho0 C
  dsimp only at raw
  rw [ActualMarkedIdentityBox.witnessed_mode_energy n b terminal k false false,
    ActualMarkedIdentityBox.witnessed_mode_energy n b terminal k false true] at raw
  change _ ≤ (J*T₁)*(sqrt 2*(sqrt (E false)+sqrt (E true))) at raw
  have spaces := mode_bounds theta (by linarith only [height] : 1 ≤ logReference n)
    cut bhi large choices top low tp
  have rearrange : (J*T₁)*(sqrt 2*(sqrt (E false)+sqrt (E true))) =
      (J*T)*(sqrt 2*(sqrt (4*M*E false)+sqrt (4*M*E true))) := by
    rw [scale,sqrt_mul (by positivity : (0:ℝ) ≤ 4*M),sqrt_mul (by positivity : (0:ℝ) ≤ 4*M)]
    ring
  rw [rearrange] at raw
  exact raw.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add (sqrt_le_sqrt spaces.1) (sqrt_le_sqrt spaces.2)) (sqrt_nonneg _)) (mul_nonneg J0 T0))

#print axioms physical_band
#print axioms band_harmonic
#print axioms band_harmonic_frozen
#print axioms unmarked_bound
#print axioms marked_bound
#print axioms mode_bounds
#print axioms short_density
#print axioms identity_box

end
end OppermannP2.OccupiedNarrowBandEnergy
