import NearMarkedTilePrices988
import NearDiagonalFromTiles988

namespace OppermannP2.NearMarkedTile988

open Finset Real TentTailCount
open LegendreP2.FullScore (Cell)
open TailHeight (height2 height2_log)
open EulerScoreLaw (law)
open ScoreSievePhysicalAxes (ordinarySet markChecked)
open ScoreSievePhysicalPackets (mark)
open HeadTailPhysicalCuts (columnMode)
open ShiftedTailTransport (label witnessedTailColsAt)
open D9NonemptyIdentity1077 (modeColumns)
open D9SplitFold (nonemptyColumns columns_witnessed)
open ActualMarkedIdentityBox (guardedEnergy)
open NearActualPeelMass1000 (leading factor_le_leading)
open NearMarkedTilePhysical
open NearMarkedTileGeometry988
open NearMarkedTilePrices988
open NearDiagonalFromTiles988 (tileBound actualDiagonal)
open NearEnergyShell1000 (longLoss)
open PrefixCrossedMomentsAudit (dyad)
open NearScalarQuote988
open scoped Classical

noncomputable section

private theorem lower_axis {s : ℕ} (hs : s < 6) : 0 ≤ (axisFloor s : ℝ) := by
  have t : 0 ≤ axisFloor s := by interval_cases s <;> decide +kernel
  exact_mod_cast t

private theorem smooth_lower (i : ℕ) : 0.044 ≤ smoothCap i := le_max_left _ _

private theorem smooth_upper (i : ℕ) : smoothCap i ≤ 0.124 :=
  max_le (by norm_num) (min_le_left _ _)

private theorem lead_low {l : ℕ} (hl : l < 8) (he : leadingEnds[l]! ≠ 0) :
    0.043 ≤ leadingEnds[l]! := by
  interval_cases l
  · exact (he (by decide +kernel)).elim
  all_goals decide +kernel

private theorem actual_smooth {n i : ℕ} {terminal : ℕ → ℤ} {k : Cell}
    (height : 988 ≤ height2 n)
    (area : (k.1 : ℝ)+k.2 ≤ (areaEnd i : ℝ)*height2 n) (large : 3 ≤ cutoff n)
    (choices : ∀ p ∈ ordinarySet (reference n), ∃ w > 0, (terminal p,w) ∈ law p)
    {m p : ℕ} (actual : m ∈ columns n boundary terminal k) (hp : p ∈ (m/mark n m).primeFactors) :
    log (p : ℝ) ≤ (smoothCap i : ℝ)*logReference n :=
  (OccupiedSmoothSupport.witnessed_factor (log_one height)
    (by norm_num [boundary]) large choices (witnessed actual) hp).2.2.trans
      (smooth_le height area)

theorem plain_on_tile {n s i : ℕ} {terminal : ℕ → ℤ} {k : Cell}
    (height : 988 ≤ height2 n) (hs : s < 6)
    (shell : longLoss (boundary*height2 n) k.1 ∈ Ico shellEnds[s]! shellEnds[s+1]!)
    (area : (k.1 : ℝ)+k.2 ≤ (areaEnd i : ℝ)*height2 n) (large : 3 ≤ cutoff n)
    (choices : ∀ p ∈ ordinarySet (reference n), ∃ w > 0, (terminal p,w) ∈ law p) :
    4*((2^k.1 : ℕ) : ℝ)*guardedEnergy n boundary
      (modeColumns n (nonemptyColumns n boundary terminal k) false) ≤ (plainQuote s i : ℝ) := by
  let L := logReference n
  let A := modeColumns n (nonemptyColumns n boundary terminal k) false
  let T := exp ((smoothCap i : ℝ)*L)
  let j := index (axisFloor s) (smoothCap i)
  have a0 : 0 ≤ axisFloor s := by interval_cases s <;> decide +kernel
  obtain ⟨floor,idx⟩ := mesh height a0 (smooth_lower i)
  have low := mul_le_mul_of_nonneg_right (shell_floor height shell)
    (log_nonneg (by norm_num : (1:ℝ)≤2))
  rw [mul_assoc,height2_log] at low
  have jbound : (j : ℝ)/32*log T ≤ log ((2^k.1:ℕ):ℝ) := by
    push_cast
    rw [log_pow]
    exact idx.trans low
  have sub : A ⊆ witnessedTailColsAt n boundary terminal k false := by
    intro m hm
    exact columns_witnessed (mem_filter.mp hm).1
  have plain : ∀ m∈A,mark n m=1 := by
    intro m hm
    simpa [label,columnMode,markChecked] using (mem_filter.mp hm).2
  have hit := NearActualEnergy1000.plain_energy_of_bound (log_one height) (by norm_num [boundary])
    large choices sub plain (exp_pos _) (by simpa only [T,log_exp] using smooth_le height area)
    jbound (fun P primes => NearSmoothProfiles988.square_bound (exp_pos _) floor P primes j)
  have read : SmoothProfileRecurrence.profile NearSmoothProfiles988.square43 j =
      (NearProfileWords988.squareWords[min j SmoothProfileRecurrence.last]! : ℝ)/SmoothProfileRecurrence.scale :=
    NearProfileWords988.square_word j
  rw [read] at hit
  unfold plainQuote
  push_cast at hit ⊢
  rw [mul_div_assoc]
  exact hit

private theorem quote_slot {n s i j : ℕ} {terminal : ℕ → ℤ} {k : Cell}
    (height : 988 ≤ height2 n) (hs : s < 6)
    (shell : longLoss (boundary*height2 n) k.1 ∈ Ico shellEnds[s]! shellEnds[s+1]!)
    (area : (k.1 : ℝ)+k.2 ≤ (areaEnd i : ℝ)*height2 n) (large : 3 ≤ cutoff n)
    (choices : ∀ p ∈ ordinarySet (reference n), ∃ w > 0, (terminal p,w) ∈ law p)
    {A : Finset ℕ} (actual : A ⊆ columns n boundary terminal k)
    (span : ∀ m ∈ A, (quotientEnd s j : ℝ) ≤ quotientPosition n m ∧
      quotientPosition n m ≤ (quotientEnd s (j+1) : ℝ)) :
    charge n k A ≤ (markedSlot s i j : ℝ) := by
  let L := logReference n
  let c := markFloor s j
  let z := quotientEnd s j
  let w := quotientEnd s (j+1)
  let t := smoothCap i
  let top (l : ℕ) := min t (min leadingEnds[l+1]! w)
  let C (l : ℕ) := A.filter (fun m => (leadingEnds[l]! : ℝ) ≤ leadingPosition n m ∧
    leadingPosition n m ≤ (leadingEnds[l+1]! : ℝ))
  have L1 := log_one height
  have lp : 0 < L := zero_lt_one.trans_le L1
  have c124 : (0.124 : ℝ) ≤ (c : ℝ) := by
    rw [show (0.124 : ℝ) = ((0.124 : ℚ) : ℝ) by norm_num]
    exact (Rat.cast_le (K := ℝ)).2 (le_max_left (0.124 : ℚ) (axisFloor s-w))
  have c0 : 0 ≤ c := (by norm_num : (0 : ℚ) ≤ 0.124).trans (le_max_left _ _)
  have ce : 77 ≤ (c : ℝ)*L := by
    have b := mul_le_mul_of_nonneg_right c124 lp.le
    have h := anchor_floor height
    norm_num [anchorLog] at h
    linarith only [b,h]
  have tagLo (m : ℕ) (hm : m ∈ A) : (c : ℝ)*L ≤ log (mark n m : ℝ) :=
    (tag_floor height shell large (actual hm) (span m hm).2).2
  have smooth (m : ℕ) (hm : m ∈ A) (p : ℕ) (hp : p ∈ (m/mark n m).primeFactors) :
      log (p : ℝ) ≤ (t : ℝ)*L := actual_smooth height area large choices (actual hm) hp
  have tcap : (t : ℝ) ≤ 0.124 := by
    have h := (Rat.cast_le (K := ℝ)).2 (smooth_upper i)
    norm_num at h ⊢
    exact h
  have lead0 (m : ℕ) (hm : m ∈ A) : 0 ≤ leadingPosition n m := by
    have prime := Nat.prime_of_mem_primeFactors (leading_mem large (actual hm))
    apply div_nonneg _ lp.le
    exact log_nonneg (by exact_mod_cast prime.one_lt.le)
  have leadSmooth (m : ℕ) (hm : m ∈ A) : leadingPosition n m ≤ (t : ℝ) :=
    (div_le_iff₀ lp).mpr (smooth m hm _ (leading_mem large (actual hm)))
  have leadWidth (m : ℕ) (hm : m ∈ A) : leadingPosition n m ≤ (w : ℝ) := by
    have p := Nat.mem_primeFactors.mp (leading_mem large (actual hm))
    have le := Nat.le_of_dvd (Nat.pos_of_ne_zero p.2.2) p.2.1
    have lg : log (leading (m/mark n m) : ℝ) ≤ log ((m/mark n m : ℕ) : ℝ) :=
      log_le_log (by exact_mod_cast p.1.pos) (by exact_mod_cast le)
    exact (div_le_div_of_nonneg_right lg lp.le).trans (span m hm).2
  have unpeeled := bin_price (c := c) (t := t) height large choices hs actual ce tagLo
    (smooth_lower i) smooth span
  have expense (l : ℕ) (hl : l ∈ range 8) : charge n k (C l) ≤ rate c*(leadQuote s i j l : ℝ) := by
    let a := leadingEnds[l]!
    let b := top l
    let u := max 0.044 b
    let cap := max 0.044 (min b ((0.55-c-2*a)/3))
    have sub : C l ⊆ A := filter_subset _ _
    have leadBand (m : ℕ) (hm : m ∈ C l) : (a : ℝ) ≤ leadingPosition n m ∧
        leadingPosition n m ≤ (b : ℝ) := by
      obtain ⟨hA,lo,hi⟩ := mem_filter.mp hm
      refine ⟨lo,?_⟩
      unfold b top
      push_cast
      exact le_min (leadSmooth m hA) (le_min hi (leadWidth m hA))
    have uLog (m : ℕ) (hm : m ∈ C l) (p : ℕ) (hp : p ∈ (m/mark n m).primeFactors) :
        log (p : ℝ) ≤ (u : ℝ)*L := by
      have pg := factor_le_leading large (witnessed (actual (sub hm))) hp
      have gp : log (p : ℝ) ≤ log (leading (m/mark n m) : ℝ) :=
        log_le_log (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos) (by exact_mod_cast pg)
      have lB := (div_le_iff₀ lp).mp (leadBand m hm).2
      have bu : (b : ℝ) ≤ (u : ℝ) := (Rat.cast_le (K := ℝ)).2 (le_max_right (0.044 : ℚ) b)
      exact gp.trans (lB.trans (mul_le_mul_of_nonneg_right bu lp.le))
    change charge n k (C l) ≤ rate c*((if b < a then 0 else if a = 0 then harmonicMass s z u
      else min (harmonicMass s z u) (primeMass a b*harmonicMass s (max 0 (z-b)) cap) : ℚ) : ℝ)
    by_cases ba : b < a
    · rw [ite_eq_left ba,Rat.cast_zero,mul_zero]
      have empty : C l = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro m hm
        have ab := (Rat.cast_le (K := ℝ)).mp ((leadBand m hm).1.trans (leadBand m hm).2)
        exact ba.not_ge ab
      simp [empty,charge,ActualMarkedIdentityBox.guardedEnergy]
    · rw [ite_eq_right ba]
      have direct := bin_price (c := c) (t := u) height large choices hs
        (fun _ hm => actual (sub hm)) ce (fun m hm => tagLo m (sub hm)) (le_max_left _ _) uLog
        (fun m hm => span m (sub hm))
      by_cases az : a = 0
      · simpa only [ite_eq_left az] using direct
      · rw [ite_eq_right az]
        push_cast
        rw [mul_min_of_nonneg _ _ (rate_nonneg c0)]
        have peeled := peeled_price (c := c) (low := a) (high := b) (t := cap)
          height large choices hs (fun _ hm => actual (sub hm)) ce (fun m hm => tagLo m (sub hm))
          (lead_low (mem_range.mp hl) az) (le_of_not_gt ba) leadBand (le_max_left _ _) (le_max_right _ _)
          (fun m hm => span m (sub hm))
        exact le_min direct peeled
  have edges (m : ℕ) (hm : m ∈ A) : (leadingEnds[0]! : ℝ) ≤ leadingPosition n m ∧
      leadingPosition n m ≤ (leadingEnds[8]! : ℝ) := by
    have lread : leadingEnds[0]! = 0 := by decide +kernel
    have uread : leadingEnds[8]! = 0.124 := by decide +kernel
    rw [lread,uread,Rat.cast_zero]
    refine ⟨lead0 m hm,(leadSmooth m hm).trans ?_⟩
    norm_num at tcap ⊢
    exact tcap
  have grouped := NearMarkedBandEnergy1000.energy_le_intervals
    (n := n) (b := boundary) (M := ((2^k.1 : ℕ) : ℝ)) (A := A)
    (by positivity) (by decide : 0 < (8 : ℕ)) (leadingPosition n)
    (fun l => (leadingEnds[l]! : ℝ)) edges (fun l => rate c*(leadQuote s i j l : ℝ)) expense
  rw [←mul_sum] at grouped
  have quote : (markedSlot s i j : ℝ) = rate c*
      min (harmonicMass s z t : ℝ) (∑ l ∈ range 8,(leadQuote s i j l : ℝ)) := by
    unfold markedSlot rate c z t
    push_cast
    ring
  rw [quote,mul_min_of_nonneg _ _ (rate_nonneg c0)]
  exact le_min unpeeled grouped

theorem marked_on_tile {n s i : ℕ} {terminal : ℕ → ℤ} {k : Cell}
    (height : 988 ≤ height2 n) (hs : s < 6)
    (shell : longLoss (boundary*height2 n) k.1 ∈ Ico shellEnds[s]! shellEnds[s+1]!)
    (top : (k.1 : ℝ) ≤ boundary*height2 n)
    (area : (k.1 : ℝ)+k.2 ≤ (areaEnd i : ℝ)*height2 n) (large : 3 ≤ cutoff n)
    (choices : ∀ p ∈ ordinarySet (reference n), ∃ w > 0, (terminal p,w) ∈ law p) :
    charge n k (columns n boundary terminal k) ≤ (markedQuote s i : ℝ) := by
  unfold markedQuote
  push_cast
  apply NearMarkedBandEnergy1000.energy_le_intervals
    (by positivity) (by decide : 0 < (12 : ℕ)) (quotientPosition n) (fun j => (quotientEnd s j : ℝ))
    (fun _ hm => quotient_span height shell top large hm)
  intro j _
  exact quote_slot height hs shell area large choices (filter_subset _ _) (fun _ hm => (mem_filter.mp hm).2)

theorem actual_tile {n s i : ℕ} {terminal : ℕ → ℤ} {k : Cell}
    (height : 988 ≤ height2 n) (hs : s < 6)
    (shell : longLoss (boundary*height2 n) k.1 ∈ Ico shellEnds[s]! shellEnds[s+1]!)
    (top : (k.1 : ℝ) ≤ boundary*height2 n)
    (area : (k.1 : ℝ)+k.2 ≤ (areaEnd i : ℝ)*height2 n) (large : 3 ≤ cutoff n)
    (choices : ∀ p ∈ ordinarySet (reference n), ∃ w > 0, (terminal p,w) ∈ law p) :
    tileBound n terminal k s i :=
  ⟨plain_on_tile height hs shell area large choices,
    marked_on_tile height hs shell top area large choices⟩

theorem paid_near {n : ℕ} {terminal : ℕ → ℤ} {r V : ℝ} (T : Finset Cell)
    (height : 988 ≤ height2 n) (radius : 0.4949*dyad (height2 n/2) ≤ r)
    (volume : 0.56 ≤ V*((31/250 : ℝ)*logReference n))
    (long : ∀ k ∈ T, boundary*height2 n-16 < (k.1 : ℝ) ∧ (k.1 : ℝ) ≤ boundary*height2 n)
    (area : ∀ k ∈ T, 0.49*height2 n ≤ (k.1 : ℝ)+k.2 ∧ (k.1 : ℝ)+k.2 ≤ 0.55*height2 n)
    (large : 3 ≤ cutoff n)
    (choices : ∀ p ∈ ordinarySet (reference n), ∃ w > 0, (terminal p,w) ∈ law p) :
    let J := HeadTailBoxKernel.tailFee 1
      (ScoreSieveWordMasks.comparisonCost (ShiftedTailTransport.comparisonAddressSize n))
    J*(∑ k ∈ T, r*actualDiagonal n terminal r k) ≤ 0.00908*(r*V) :=
  NearDiagonalFromTiles988.paid_near_of_tiles T height radius volume long area
    (fun k hk _ _ hs _ shell bound => actual_tile height hs shell (long k hk).2 bound large choices)

theorem paid_near_with_decay {n : ℕ} {terminal : ℕ → ℤ} {r V : ℝ} (T : Finset Cell)
    (height : 988 ≤ height2 n) (radius : 0.4949*dyad (height2 n/2) ≤ r)
    (volume : 0.56 ≤ V*((31/250 : ℝ)*logReference n))
    (long : ∀ k ∈ T, boundary*height2 n-16 < (k.1 : ℝ) ∧ (k.1 : ℝ) ≤ boundary*height2 n)
    (area : ∀ k ∈ T, 0.49*height2 n ≤ (k.1 : ℝ)+k.2 ∧ (k.1 : ℝ)+k.2 ≤ 0.55*height2 n)
    (large : 3 ≤ cutoff n)
    (choices : ∀ p ∈ ordinarySet (reference n), ∃ w > 0, (terminal p,w) ∈ law p) :
    let J := HeadTailBoxKernel.tailFee 1
      (ScoreSieveWordMasks.comparisonCost (ShiftedTailTransport.comparisonAddressSize n))
    J*(∑ k ∈ T, r*actualDiagonal n terminal r k) ≤
      (0.00908*NearScalarNormalized988.nearDecay (height2 n))*(r*V) :=
  NearDiagonalFromTiles988.paid_near_of_tiles_with_decay T height radius volume long area
    (fun k hk _ _ hs _ shell bound => actual_tile height hs shell (long k hk).2 bound large choices)

#print axioms marked_on_tile
#print axioms actual_tile
#print axioms paid_near

end
end OppermannP2.NearMarkedTile988
