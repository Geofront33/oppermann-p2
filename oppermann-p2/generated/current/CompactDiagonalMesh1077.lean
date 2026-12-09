import CompactDiagonalEnergy1077

/-! The same area and quotient mesh controls the actual occupied
near-long columns throughout the anchored ray. -/

namespace OppermannP2.CompactDiagonalMesh1077

open Finset Real TentTailCount
open LegendreP2.FullScore (Cell)
open TailHeight (height2 height2_log)
open EulerScoreLaw (law)
open ScoreSievePhysicalAxes (ordinarySet)
open ScoreSievePhysicalPackets (mark)
open ActualMarkedIdentityBox (guardedEnergy)
open CompactDiagonalEnergy1077
open CompactDiagonalGeometry1077 (height_floor smoothEnd marked_quotient_log)
open SmoothProfileRecurrence (profile square1077 harmonic1077)
open scoped Classical

noncomputable section

def nearLong : ℚ := 0.4444-16/1077

def areaEnd (i : ℕ) : ℚ := 0.55-0.004*(i : ℚ)

def smoothCap (i : ℕ) : ℚ :=
  max 0.044 (min (31/250) (1.000456*(areaEnd i+2/1077)-0.4444))

def quotientLeft : ℚ := nearLong-0.4

def quotientRight : ℚ := 0.4444+1/1077-31/250

def quotientStep : ℚ := (quotientRight-quotientLeft)/12

def quotientEnd (j : ℕ) : ℚ := quotientLeft+(j : ℚ)*quotientStep

def plainIndex (i : ℕ) : ℕ := ⌊32*nearLong/smoothCap i⌋₊

def quotientIndex (i j : ℕ) : ℕ := ⌊32*quotientEnd j/smoothCap i⌋₊

def markFloor (j : ℕ) : ℚ := max (31/250) (nearLong-quotientEnd (j+1))

def plainQuote (i : ℕ) : ℝ := (0.896 : ℝ)^2*profile square1077 (plainIndex i)

def markQuote (i j : ℕ) : ℝ :=
  let c := (markFloor j : ℝ)
  2.004*((1-(263/125 : ℝ)*c)^2/c)*profile harmonic1077 (quotientIndex i j)*
    (1/(1077*0.6931471803)+(quotientStep : ℝ)/2)

def markedQuote (i : ℕ) : ℝ := ∑ j ∈ range 12, markQuote i j

private theorem smooth_cast (i : ℕ) : (smoothCap i : ℝ) = smoothEnd (areaEnd i : ℝ) := by
  unfold smoothCap smoothEnd
  push_cast
  norm_num

private theorem quotient_cast (j : ℕ) :
    (quotientEnd j : ℝ) = (quotientLeft : ℝ)+(j : ℝ)*(quotientStep : ℝ) := by
  unfold quotientEnd
  push_cast
  rfl

private theorem step_pos : (0 : ℝ) < quotientStep := by
  norm_num [quotientStep, quotientLeft, quotientRight, nearLong]

private theorem quotient_nonneg (j : ℕ) : (0 : ℝ) ≤ quotientEnd j := by
  rw [quotient_cast]
  exact add_nonneg (by norm_num [quotientLeft, nearLong]) (mul_nonneg (by positivity) step_pos.le)

theorem near_long {h : ℝ} {m : ℕ} (height : 1077 ≤ h) (near : 0.4444*h-16 ≤ (m : ℝ)) :
    (nearLong : ℝ)*h ≤ (m : ℝ) := by
  norm_num [nearLong]
  linarith only [height, near]

theorem plain_on_tile {n i : ℕ} {terminal : ℕ → ℤ} {k : Cell}
    (height : 1077 ≤ height2 n) (near : 0.4444*height2 n-16 ≤ (k.1 : ℝ))
    (area : (k.1 : ℝ)+k.2 ≤ (areaEnd i : ℝ)*height2 n) (large : 3 ≤ cutoff n)
    (choices : ∀ p ∈ ordinarySet (reference n), ∃ w > 0, (terminal p,w) ∈ law p) :
    4*((2^k.1 : ℕ) : ℝ)*guardedEnergy n 0.4444 (plainColumns n terminal k) ≤ plainQuote i := by
  have energy := plain_energy height area (by norm_num [nearLong]) (near_long height near)
    large choices (A := plainColumns n terminal k) (filter_subset _ _)
    (fun _ hm => (mem_filter.mp hm).2)
  have index : ⌊32*(nearLong : ℝ)/smoothEnd (areaEnd i : ℝ)⌋₊ = plainIndex i := by
    unfold plainIndex
    rw [← smooth_cast, show 32*(nearLong : ℝ)/(smoothCap i : ℝ) =
      ((32*nearLong/smoothCap i : ℚ) : ℝ) by push_cast; norm_num,
      ← Int.floor_toNat, Rat.floor_cast, Int.floor_toNat]
  simpa only [index, plainQuote] using energy

private theorem quotient_span {n m : ℕ} {terminal : ℕ → ℤ} {k : Cell}
    (height : 1077 ≤ height2 n) (near : 0.4444*height2 n-16 ≤ (k.1 : ℝ))
    (top : (k.1 : ℝ) ≤ 0.4444*height2 n) (large : 3 ≤ cutoff n)
    (hm : m ∈ markedColumns n terminal k) :
    let L := logReference n
    (quotientLeft : ℝ) ≤ log ((m/mark n m : ℕ) : ℝ)/L ∧
      log ((m/mark n m : ℕ) : ℝ)/L ≤ (quotientRight : ℝ) := by
  intro L
  obtain ⟨column, tagged⟩ := mem_filter.mp hm
  obtain ⟨_, _, _, bot, high⟩ := marked_quotient_log large (columns_witnessed column)
    tagged (columns_mark_cap column)
  have Lpos : 0 < L := by have := height_floor height; change 0 < logReference n; linarith
  have l2 : 0 ≤ log (2 : ℝ) := log_nonneg (by norm_num)
  have anchor := mul_le_mul_of_nonneg_right height l2
  have low := mul_le_mul_of_nonneg_right (near_long height near) l2
  have upper := mul_le_mul_of_nonneg_right top l2
  rw [height2_log] at anchor
  rw [mul_assoc, height2_log] at low upper
  constructor
  · apply (le_div_iff₀ Lpos).mpr
    norm_num [quotientLeft, nearLong] at low ⊢
    linarith only [low, bot]
  · apply (div_le_iff₀ Lpos).mpr
    norm_num [quotientRight]
    linarith only [anchor, upper, high]

private theorem marked_interval_quote {n i j : ℕ} {terminal : ℕ → ℤ} {k : Cell} {A : Finset ℕ}
    (height : 1077 ≤ height2 n) (near : 0.4444*height2 n-16 ≤ (k.1 : ℝ))
    (top : (k.1 : ℝ) ≤ 0.4444*height2 n)
    (area : (k.1 : ℝ)+k.2 ≤ (areaEnd i : ℝ)*height2 n) (large : 3 ≤ cutoff n)
    (choices : ∀ p ∈ ordinarySet (reference n), ∃ w > 0, (terminal p,w) ∈ law p)
    (sub : A ⊆ markedColumns n terminal k)
    (span : ∀ m ∈ A, (quotientEnd j : ℝ)*logReference n ≤ log ((m/mark n m : ℕ) : ℝ) ∧
      log ((m/mark n m : ℕ) : ℝ) ≤ (quotientEnd (j+1) : ℝ)*logReference n) :
    4*((2^k.1 : ℕ) : ℝ)*guardedEnergy n 0.4444 A ≤ markQuote i j := by
  let L := logReference n
  let L0 : ℝ := 1077*0.6931471803
  let M := ((2^k.1 : ℕ) : ℝ)
  let a := (quotientEnd j : ℝ)
  let b := (quotientEnd (j+1) : ℝ)
  let t := smoothEnd (areaEnd i : ℝ)
  let c := max (31/250 : ℝ) (log M/L-b)
  let cb := (markFloor j : ℝ)
  have floorL : L0 ≤ L := height_floor height
  have L0pos : 0 < L0 := by norm_num [L0]
  have Lpos : 0 < L := L0pos.trans_le floorL
  have bdiff : b-a = (quotientStep : ℝ) := by
    unfold a b
    rw [quotient_cast, quotient_cast, Nat.cast_succ]
    ring
  have ord : a*L ≤ b*L := mul_le_mul_of_nonneg_right (by linarith only [bdiff,step_pos]) Lpos.le
  have tp : 0 < t := (by norm_num : (0 : ℝ) < 0.044).trans_le (le_max_left _ _)
  have idx : (quotientIndex i j : ℝ) ≤ 32*a/t := by
    have eq : 32*a/(smoothCap i : ℝ) = ((32*quotientEnd j/smoothCap i : ℚ) : ℝ) := by
      unfold a
      push_cast
      norm_num
    have den : 0 ≤ (smoothCap i : ℝ) := by rw [smooth_cast]; exact tp.le
    have positive : (0 : ℚ) ≤ 32*quotientEnd j/smoothCap i := by
      apply (Rat.cast_le (K := ℝ)).mp
      rw [Rat.cast_zero, ← eq]
      exact div_nonneg (mul_nonneg (by norm_num) (quotient_nonneg j)) den
    have h : (quotientIndex i j : ℚ) ≤ 32*quotientEnd j/smoothCap i := Nat.floor_le positive
    rw [show t = (smoothCap i : ℝ) from (smooth_cast i).symm, eq]
    exact_mod_cast h
  have mesh : (quotientIndex i j : ℝ)/32*(t*L) ≤ a*L := by
    have h := (le_div_iff₀ tp).mp idx
    have h' : (quotientIndex i j : ℝ)/32*t ≤ a := by linarith only [h]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h' Lpos.le
  have raw := marked_interval (j := quotientIndex i j) height area large choices
    (fun m hm => (mem_filter.mp (sub hm)).1) (fun m hm => (mem_filter.mp (sub hm)).2) ord mesh span
  have logM : log M = (k.1 : ℝ)*log 2 := by unfold M; push_cast; rw [log_pow]
  have l2 : 0 ≤ log (2 : ℝ) := log_nonneg (by norm_num)
  have lower := mul_le_mul_of_nonneg_right (near_long height near) l2
  have upper := mul_le_mul_of_nonneg_right top l2
  rw [mul_assoc, height2_log, ← logM] at lower upper
  have mark_floor : cb = max (31/250 : ℝ) ((nearLong : ℝ)-b) := by
    unfold cb markFloor b
    push_cast
    norm_num
  have cbpos : 0 < cb := by rw [mark_floor]; exact (by norm_num : (0 : ℝ) < 31/250).trans_le (le_max_left _ _)
  have c_le : cb ≤ c := by
    rw [mark_floor]
    exact max_le_max le_rfl (sub_le_sub_right ((le_div_iff₀ Lpos).mpr lower) _)
  have cpos := cbpos.trans_le c_le
  have ccap : c ≤ 0.4444 := by
    apply max_le (by norm_num)
    have b0 : 0 ≤ b := quotient_nonneg (j+1)
    linarith only [(div_le_iff₀ Lpos).mpr upper, b0]
  have weight : (1-(263/125 : ℝ)*c)^2/c ≤ (1-(263/125 : ℝ)*cb)^2/cb := by
    have lo : 0 ≤ 1-(263/125 : ℝ)*c := by linarith only [ccap]
    have hi : 1-(263/125 : ℝ)*c ≤ 1-(263/125 : ℝ)*cb := by linarith only [c_le]
    exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ lo hi 2) cpos.le).trans
      (div_le_div_of_nonneg_left (sq_nonneg _) cbpos c_le)
  have factor : max ((31/250 : ℝ)*L) (log M-b*L) = c*L := by
    rw [show log M-b*L = (log M/L-b)*L by field_simp [Lpos.ne']]
    rw [← max_mul_of_nonneg _ _ Lpos.le]
  have grow : 1/L+(quotientStep : ℝ)/2 ≤ 1/L0+(quotientStep : ℝ)/2 :=
    add_le_add (div_le_div_of_nonneg_left zero_le_one L0pos floorL) le_rfl
  change 4*M*guardedEnergy n 0.4444 A ≤
    2.004*(1-(263/125 : ℝ)*max ((31/250 : ℝ)*L) (log M-b*L)/L)^2/
      max ((31/250 : ℝ)*L) (log M-b*L)*
      (profile harmonic1077 (quotientIndex i j)*(1+(b*L-a*L)/2)) at raw
  rw [factor, show (263/125 : ℝ)*(c*L)/L = (263/125 : ℝ)*c by field_simp [Lpos.ne'],
    ← sub_mul, bdiff] at raw
  refine raw.trans ?_
  calc
    _ = 2.004*((1-(263/125 : ℝ)*c)^2/c)*
        profile harmonic1077 (quotientIndex i j)*(1/L+(quotientStep : ℝ)/2) := by
      field_simp [cpos.ne', Lpos.ne']
    _ ≤ _ := by
      unfold markQuote
      have term := SmoothProfileRecurrence.profile_nonneg harmonic1077 (quotientIndex i j)
      have root : 0 ≤ 1/L+(quotientStep : ℝ)/2 := by
        exact add_nonneg (by positivity) (div_nonneg step_pos.le (by norm_num))
      have right0 : 0 ≤ 2.004*((1-(263/125 : ℝ)*cb)^2/cb)*profile harmonic1077 (quotientIndex i j) :=
        mul_nonneg (mul_nonneg (by norm_num) (div_nonneg (sq_nonneg _) cbpos.le)) term
      exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left weight (by norm_num)) term)
        grow root right0

theorem marked_on_tile {n i : ℕ} {terminal : ℕ → ℤ} {k : Cell}
    (height : 1077 ≤ height2 n) (near : 0.4444*height2 n-16 ≤ (k.1 : ℝ))
    (top : (k.1 : ℝ) ≤ 0.4444*height2 n)
    (area : (k.1 : ℝ)+k.2 ≤ (areaEnd i : ℝ)*height2 n) (large : 3 ≤ cutoff n)
    (choices : ∀ p ∈ ordinarySet (reference n), ∃ w > 0, (terminal p,w) ∈ law p) :
    4*((2^k.1 : ℕ) : ℝ)*guardedEnergy n 0.4444 (markedColumns n terminal k) ≤ markedQuote i := by
  let A := markedColumns n terminal k
  let L := logReference n
  let a := (quotientLeft : ℝ)
  let d := (quotientStep : ℝ)
  let u (m : ℕ) := log ((m/mark n m : ℕ) : ℝ)/L
  let q (m : ℕ) := (u m-a)/d
  let bin (m : ℕ) := min ⌊q m⌋₊ 11
  let fibre (j : ℕ) := A.filter (fun m => bin m = j)
  have Lpos : 0 < L := by have := height_floor height; change 0 < logReference n; linarith
  have dp : 0 < d := step_pos
  have classified (m : ℕ) (_ : m ∈ A) : bin m ∈ range 12 :=
    mem_range.mpr ((min_le_right _ _).trans_lt (by decide))
  have bounds (j : ℕ) (hj : j ∈ range 12) (m : ℕ) (hm : m ∈ fibre j) :
      (quotientEnd j : ℝ)*L ≤ log ((m/mark n m : ℕ) : ℝ) ∧
      log ((m/mark n m : ℕ) : ℝ) ≤ (quotientEnd (j+1) : ℝ)*L := by
    obtain ⟨member, addr⟩ := mem_filter.mp hm
    obtain ⟨lo, hi⟩ := quotient_span height near top large member
    have q0 : 0 ≤ q m := div_nonneg (sub_nonneg.mpr lo) dp.le
    have j_le : (j : ℝ) ≤ ⌊q m⌋₊ := by
      have h : j ≤ ⌊q m⌋₊ := by rw [← addr]; exact min_le_left _ _
      exact_mod_cast h
    have left := (le_div_iff₀ dp).mp (j_le.trans (Nat.floor_le q0))
    have upper : u m ≤ (quotientEnd (j+1) : ℝ) := by
      by_cases last : j=11
      · rw [last, show quotientEnd (11+1) = quotientRight by
          norm_num [quotientEnd, quotientStep, quotientLeft, quotientRight, nearLong]]
        exact hi
      · have addr' : min ⌊q m⌋₊ 11 = j := addr
        have before : ⌊q m⌋₊ < j+1 := by omega
        have endCell := (div_lt_iff₀ dp).mp ((Nat.floor_lt q0).mp before)
        rw [quotient_cast]
        linarith only [endCell]
    have lower : (quotientEnd j : ℝ) ≤ u m := by
      rw [quotient_cast]
      linarith only [left]
    exact ⟨(le_div_iff₀ Lpos).mp lower, (div_le_iff₀ Lpos).mp upper⟩
  have total : guardedEnergy n 0.4444 A = ∑ j ∈ range 12, guardedEnergy n 0.4444 (fibre j) :=
    (sum_fiberwise_of_maps_to (t := range 12) classified
      (fun m => ‖ShiftedTailTransport.guardedColumnAt n 0.4444 m/(m : ℂ)‖^2)).symm
  change 4*((2^k.1 : ℕ) : ℝ)*guardedEnergy n 0.4444 A ≤ _
  rw [total, mul_sum]
  exact sum_le_sum (fun j hj => marked_interval_quote height near top area large choices
    (filter_subset _ _) (bounds j hj))

theorem eta_on_tile {n i : ℕ} {terminal : ℕ → ℤ} {k : Cell}
    (height : 1077 ≤ height2 n) (near : 0.4444*height2 n-16 ≤ (k.1 : ℝ))
    (top : (k.1 : ℝ) ≤ 0.4444*height2 n)
    (area : (k.1 : ℝ)+k.2 ≤ (areaEnd i : ℝ)*height2 n) (large : 3 ≤ cutoff n)
    (choices : ∀ p ∈ ordinarySet (reference n), ∃ w > 0, (terminal p,w) ∈ law p) :
    let M := ((2^k.1 : ℕ) : ℝ)
    sqrt (2*M*guardedEnergy n 0.4444 (plainColumns n terminal k)) +
      sqrt (2*M*guardedEnergy n 0.4444 (markedColumns n terminal k)) ≤
        sqrt (plainQuote i/2)+sqrt (markedQuote i/2) := by
  intro M
  have plain := plain_on_tile (terminal := terminal) height near area large choices
  have marked := marked_on_tile (terminal := terminal) height near top area large choices
  exact add_le_add (sqrt_le_sqrt (by linarith only [plain]))
    (sqrt_le_sqrt (by linarith only [marked]))

end

end OppermannP2.CompactDiagonalMesh1077
