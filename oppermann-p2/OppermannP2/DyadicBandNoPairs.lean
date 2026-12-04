import OppermannP2.FineD9
import OppermannP2.HalfTablePacked

/-! The original high D9 pilot has a positive integer margin with zero
pair refund. The table and marked-cofactor inputs are explicit. -/

namespace OppermannP2.DyadicBandNoPairs

open Finset SievePointwise
open HalfTable (Table Bounds scale halfTableVolume quarterPrefix)
open LegendreP2.DyadicPrimeMass (Theta4 boundary boundary_log)
open private FineD9.marked_coverage FineD9.sum_over_quarters from OppermannP2.FineD9

abbrev Z : ℕ := 1436
abbrev Y : ℕ := 7062
abbrev offset : ℕ := 152
abbrev width : ℕ := 28913
abbrev split : ℕ := 6980
abbrev roughWord : ℕ := 8781111239809
abbrev modelWord : ℕ := 8425924859677
abbrev topWord : ℕ := 15677464930

def cap (h : ℕ) : ℕ := 4*(h+1)

def initial (j : ℕ) : ℕ := scale*(3*Y-j)/Y

def analyticWord (h : ℕ) : ℕ := modelWord + if h = 3591 then 5406601 else 4169060

def marginWord (j mark : ℕ) : ℤ :=
  ((roughWord*initial j/scale:ℕ):ℤ) - ((mark+topWord:ℕ):ℤ) - 1

def pilotMargin (h j : ℕ) : ℤ := marginWord j (analyticWord h)

theorem exact_margin :
    pilotMargin 3591 14368 = 36106292157 ∧ pilotMargin 3592 14372 = 31133804838 := by
  norm_num [pilotMargin,marginWord,initial,analyticWord,scale]

/-- At the quarter-height cut strictly below 3592.3 the same marked
bounds leave a larger positive margin. -/
theorem narrow_margin : pilotMargin 3592 14369 = 34864098483 := by
  norm_num [pilotMargin,marginWord,initial,analyticWord,scale]

private def parameters (h j : ℕ) : Prop :=
  (h = 3591 ∧ j = 14368) ∨ (h = 3592 ∧ (j = 14369 ∨ j = 14372))

private theorem margin_pos {h j : ℕ} (choice : parameters h j) : 0 < pilotMargin h j := by
  rcases choice with ⟨rfl,rfl⟩ | ⟨rfl,rfl|rfl⟩
  · rw [exact_margin.1]; decide
  · rw [narrow_margin]; decide
  · rw [exact_margin.2]; decide

set_option exponentiation.threshold 2048 in
theorem square_word {h : ℕ} (height : h = 3591 ∨ h = 3592) :
    dyadicSquareDebit (4*h) Z scale = 1 := by
  rcases height with rfl | rfl <;>
    norm_num [dyadicSquareDebit,Nat.ceilDiv_eq_add_pred_div,scale]

private theorem window_x (n : ℕ) : (n+1)^2-1 = n^2+2*n := by
  have eq : (n+1)^2 = n^2+2*n+1 := by ring
  rw [eq]
  omega

private theorem large_of_height {n h : ℕ} (hl : 3591 ≤ h) (height : 2^h ≤ (n+1)^2-1) :
    1999 ≤ n := by
  have hpow : (1999:ℕ)^2 ≤ 2^h :=
    (by decide : (1999:ℕ)^2 ≤ 2^22).trans (Nat.pow_le_pow_right (by decide) (by omega))
  exact (Nat.le_sqrt'.mpr hpow).trans ((binary_height_start_iff n h).mp height)

private theorem pilot_parameters {h j : ℕ} (choice : parameters h j) :
    2*Y ≤ j ∧ j < 3*Y ∧ j ≤ Z+2*Y := by
  rcases choice with ⟨rfl,rfl⟩ | ⟨rfl,rfl|rfl⟩ <;> decide

private theorem real_initial {j : ℕ} (hcap : j < 3*Y) :
    (initial j:ℝ)*Y ≤ (scale:ℝ)*(3*Y-(j:ℝ)) := by
  have round := Nat.div_mul_le_self (scale*(3*Y-j)) Y
  have hr : (initial j:ℝ)*Y ≤ ((scale*(3*Y-j):ℕ):ℝ) := by
    exact_mod_cast round
  simpa only [Nat.cast_mul,Nat.cast_sub hcap.le,Nat.cast_ofNat] using hr

private theorem volume_pos {n : ℕ} (hn : 1999 ≤ n) : 0 < halfTableVolume n Z := by
  unfold halfTableVolume
  exact mul_pos (Nat.cast_pos.mpr (by unfold halfRadius; omega))
    (LegendreP2.BlockSieve.V_pos (fun _ hp => (HalfTable.mem_quarterPrefix.mp hp).1))

private theorem volume_normal (theta : Theta4) {n : ℕ} (hn : 1999 ≤ n) :
    Real.sqrt ((n^2+2*n:ℕ):ℝ) ≤ (31:ℝ)/50*Z*halfTableVolume n Z := by
  have same : Volume.sievePrimes (boundary Z) = quarterPrefix Z := by
    ext p
    exact Volume.mem_sievePrimes.trans HalfTable.mem_quarterPrefix.symm
  have original := ExplicitPrimeEstimates.half_normalization theta hn (show 88 ≤ Z by decide)
  unfold Volume.sieveVolume at original
  change Real.sqrt ((n^2+2*n:ℕ):ℝ) ≤
    (31:ℝ)/50*Z*((halfRadius n:ℝ)*LegendreP2.BlockSieve.V
      (Volume.sievePrimes (boundary Z))) at original
  rw [same] at original
  exact original

noncomputable def markMass (n A : ℕ) (lo hi : ℕ) : ℝ :=
  ∑ p ∈ FinePrimeMass.block (4*lo) (4*hi),
    max 0 ((Y:ℝ)-score p)*SieveMass.cofactorMass n A p (boundary Z)

def topLaneAt (s : ℕ) (t : Table) : ℕ :=
  ∑ q ∈ Ico split Y, FineD9.markedRangeWord t s (4*q) (4*(q+1)) Y

def topLane (t : Table) : ℕ := topLaneAt offset t

/-- The physical upper word only uses the archived top-quarter addresses.
Each block uses the checked exact whole-quarter rounding formula. -/
theorem top_lane_sound_at (theta : Theta4) {n A s : ℕ} (hn : 2 ≤ n) {t : Table}
    (room : s+4*Y < width) (table : Bounds s n A width (quarterPrefix Z) t) :
    (scale:ℝ)*markMass n A split Y ≤ (topLaneAt s t:ℝ)*Y*halfTableVolume n Z := by
  unfold markMass topLaneAt
  rw [FineD9.sum_over_quarters _ _ (by decide),mul_sum,Nat.cast_sum,sum_mul,sum_mul]
  apply sum_le_sum
  intro q hq
  obtain ⟨lo,hi⟩ := mem_Ico.mp hq
  norm_num [split,Y] at lo hi
  change s+4*7062 < 28913 at room
  exact FineD9.markedRangeWord_sound theta hn (by omega) (by omega) (by omega)
    (by change 4*(q+1) ≤ 4*7062; omega) (by change s + 4*(q+1) < 28913; omega) table

theorem top_lane_sound (theta : Theta4) {n A : ℕ} (hn : 2 ≤ n) {t : Table}
    (table : Bounds offset n A width (quarterPrefix Z) t) :
    (scale:ℝ)*markMass n A split Y ≤ (topLane t:ℝ)*Y*halfTableVolume n Z :=
  top_lane_sound_at theta hn (by decide) table

private theorem marked_sum_bound {n A mark T : ℕ}
    (main : (scale:ℝ)*markMass n A Z split ≤ (mark:ℝ)*Y*halfTableVolume n Z)
    (top : (scale:ℝ)*markMass n A split Y ≤ (T:ℝ)*Y*halfTableVolume n Z) :
    (scale:ℝ)*(∑ p ∈ SieveMass.marks n A (boundary Z),
      max 0 ((Y:ℝ)-score p)*SieveMass.cofactorMass n A p (boundary Z)) ≤
      ((mark+T:ℕ):ℝ)*Y*halfTableVolume n Z := by
  have covered := FineD9.marked_coverage (n := n) (left := A)
    (show 160 ≤ Z by decide) (show Z ≤ Y by decide)
  have split_eq : markMass n A Z Y = markMass n A Z split + markMass n A split Y := by
    unfold markMass
    rw [FineD9.sum_over_bins (4*Z) (4*Y) (by decide),
      FineD9.sum_over_bins (4*Z) (4*split) (by decide),
      FineD9.sum_over_bins (4*split) (4*Y) (by decide)]
    exact (sum_Ico_consecutive _ (show 4*Z ≤ 4*split by decide) (show 4*split ≤ 4*Y by decide)).symm
  change (scale:ℝ)*_ ≤ _
  refine (mul_le_mul_of_nonneg_left covered (Nat.cast_nonneg scale)).trans ?_
  change (scale:ℝ)*markMass n A Z Y ≤ _
  rw [split_eq,mul_add,Nat.cast_add,add_mul,add_mul]
  exact add_le_add main top

/-- Realize the margin using the physical words at a chosen offset and a selected set of pair credits. -/
theorem holdsAt_of_score_data_with_refund (theta : Theta4) {n a j s B T mark credit : ℕ}
    (hn : 1999 ≤ n) (room : s+4*Y < width)
    (scores : 2*Y ≤ j ∧ j < 3*Y ∧ j ≤ Z+2*Y)
    (square : dyadicSquareDebit a Z scale = 1) (hp : 2^a ≤ (n^2+2*n)^4)
    (hi : ((n+1)^2-1)^4 ≤ 2^j) {t : Table}
    (table : ∀ A ∈ ({n^2,n*(n+1)}:Finset ℕ), Bounds s n A width (quarterPrefix Z) t)
    (rough : B ≤ scale-t false s) (top : topLaneAt s t ≤ T)
    (positive : (0:ℤ) < ((B*initial j/scale:ℕ):ℤ)-((mark+T:ℕ):ℤ)-1+(credit:ℤ))
    (main : ∀ A ∈ ({n^2,n*(n+1)}:Finset ℕ),
      (scale:ℝ)*markMass n A Z split ≤ (mark:ℝ)*Y*halfTableVolume n Z)
    (pairs : Finset (ℕ×ℕ))
    (good : ∀ r∈pairs, r.1.Prime ∧ r.2.Prime ∧ r.1<r.2 ∧ boundary Z ≤ (r.1:ℝ))
    (refunds : ∀ A ∈ ({n^2,n*(n+1)}:Finset ℕ), (credit:ℝ)*Y*halfTableVolume n Z ≤
      (scale:ℝ)*∑ r∈pairs,SieveMass.pairRefundMass n A j Y r) :
    HoldsAt n := by
  have hn₂ : 2 ≤ n := by omega
  have ⟨capLo,capHi,capCut⟩ := scores
  have x : 0 < n^2+2*n := by positivity
  have scoreCap : score (n^2+2*n) ≤ (j:ℝ) := (score_le_iff_pow_le x).mpr (window_x n ▸ hi)
  have capLoR : 2*(Y:ℝ) ≤ (j:ℝ) := by exact_mod_cast capLo
  have capHiR : (j:ℝ) ≤ 3*(Y:ℝ) := by exact_mod_cast capHi.le
  have capCutR : (j:ℝ) ≤ (Z:ℝ)+2*Y := by exact_mod_cast capCut
  have vl := volume_pos hn
  have comps (A : ℕ) (hA : A ∈ ({n^2,n*(n+1)}:Finset ℕ)) :
      HalfComponents n A (boundary Z) (j:ℝ) Y (halfTableVolume n Z) := by
    have base := HalfTable.rough_word_sound hn₂ (le_rfl : s ≤ s)
      (show s < width by omega) (table A hA)
    have bR : (B:ℝ) ≤ ((scale-t false s:ℕ):ℝ) := by exact_mod_cast rough
    have topR : (topLaneAt s t:ℝ) ≤ (T:ℝ) := by exact_mod_cast top
    have topCost := (top_lane_sound_at theta hn₂ room (table A hA)).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right topR (by norm_num)) vl.le)
    have Apos : 1 ≤ A := by
      rcases mem_insert.mp hA with rfl | hh
      · have : 0 < n^2 := by positivity
        omega
      · obtain rfl := mem_singleton.mp hh
        have : 0 < n*(n+1) := by positivity
        omega
    apply SieveMass.halfComponents_of_masses (anchor := a) (Z := Z) (Q := scale)
      (B := B) (L := initial j) (M := ((mark+T:ℕ):ℤ))
      (F := credit) (by omega) Apos (by decide) (by decide) vl
      (sub_nonneg.mpr capHiR) (by linarith only [capLoR]) hp (volume_normal theta hn)
      (real_initial capHi) pairs (fun r => (r.1:ℝ)+1)
      (fun r => max 0 ((j:ℝ)-Y-(score r.1+score r.2))) ?_
      ((mul_le_mul_of_nonneg_right bR vl.le).trans base)
      (by simpa only [Int.cast_natCast,boundary] using marked_sum_bound (main A hA) topCost)
      (by simpa only [Int.cast_natCast,SieveMass.pairRefundMass] using refunds A hA) ?_
    · dsimp only
      intro r member
      obtain ⟨p,q,lt,above⟩ := good r member
      exact ⟨p,q,lt,above,by linarith,le_rfl⟩
    · rwa [square,Int.natCast_one]
  have logEq : 4*Real.logb 2 (boundary Z) = (Z:ℝ) := by
    rw [Real.logb,boundary_log]
    field_simp [(Real.log_pos (by norm_num : (1:ℝ)<2)).ne']
  have zBig : 1 < boundary Z := by
    unfold boundary
    rw [show (Z:ℝ)/4 = ((359:ℕ):ℝ) by norm_num, Real.rpow_natCast]
    exact one_lt_pow₀ (by norm_num) (by decide)
  apply holdsAt_of_halfComponents hn₂ zBig (by norm_num : (0:ℝ) < Y) _
    (sub_nonneg.mpr capHiR) scoreCap
    (comps _ (mem_insert_self ..)) (comps _ (mem_insert_of_mem (mem_singleton_self _)))
  rw [logEq]
  linarith only [capCutR]

/-- Realize the pair-free margin using the physical words at a chosen offset. -/
theorem holdsAt_of_score_data (theta : Theta4) {n a j s B T mark : ℕ}
    (hn : 1999 ≤ n) (room : s+4*Y < width)
    (scores : 2*Y ≤ j ∧ j < 3*Y ∧ j ≤ Z+2*Y)
    (square : dyadicSquareDebit a Z scale = 1) (hp : 2^a ≤ (n^2+2*n)^4)
    (hi : ((n+1)^2-1)^4 ≤ 2^j) {t : Table}
    (table : ∀ A ∈ ({n^2,n*(n+1)}:Finset ℕ), Bounds s n A width (quarterPrefix Z) t)
    (rough : B ≤ scale-t false s) (top : topLaneAt s t ≤ T)
    (positive : (0:ℤ) < ((B*initial j/scale:ℕ):ℤ)-((mark+T:ℕ):ℤ)-1)
    (main : ∀ A ∈ ({n^2,n*(n+1)}:Finset ℕ),
      (scale:ℝ)*markMass n A Z split ≤ (mark:ℝ)*Y*halfTableVolume n Z) : HoldsAt n :=
  holdsAt_of_score_data_with_refund theta (credit:=0) hn room scores square hp hi table rough top
    (by simpa using positive) main ∅ (by simp) (by simp)

private theorem holdsAt_of_score_bounds (theta : Theta4) {n h j mark : ℕ}
    (height : h = 3591 ∨ h = 3592) (scores : 2*Y ≤ j ∧ j < 3*Y ∧ j ≤ Z+2*Y)
    (lo : 2^h ≤ (n+1)^2-1)
    (hi : ((n+1)^2-1)^4 ≤ 2^j) {t : Table}
    (table : ∀ A ∈ ({n^2,n*(n+1)}:Finset ℕ), Bounds offset n A width (quarterPrefix Z) t)
    (rough : roughWord ≤ scale-t false offset) (top : topLane t ≤ topWord)
    (positive : 0 < marginWord j mark)
    (main : ∀ A ∈ ({n^2,n*(n+1)}:Finset ℕ),
      (scale:ℝ)*markMass n A Z split ≤ (mark:ℝ)*Y*halfTableVolume n Z) : HoldsAt n := by
  have hn := large_of_height (by rcases height with rfl | rfl <;> decide) lo
  have hp : 2^(4*h) ≤ (n^2+2*n)^4 := by
    rw [← window_x]
    exact (quarter_score_le_iff _ h).mpr lo
  exact holdsAt_of_score_data theta hn (by decide) scores (square_word height) hp hi table rough top positive main

set_option exponentiation.threshold 15000 in
/-- A packed replay at the high pilot's common width gives the actual
cofactor bounds for either half throughout both pilot cells. -/
theorem table_of_packed_replay (theta : Theta4) (root : ExplicitPrimeEstimates.ThetaRoot)
    {n A : ℕ} (lo : 2^3591 ≤ (n+1)^2-1) {r : HalfTable.Packed.Rows}
    (checked : HalfTable.Packed.replay width 14432 1348 0 = some r) :
    Bounds offset n A width (quarterPrefix Z) (HalfTable.Packed.read r) := by
  have large : (2:ℕ)^48 ≤ n := by
    apply ((Nat.le_sqrt'.mpr ?_).trans ((binary_height_start_iff n 3591).mp lo))
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by decide)
  have score : 2^14364 ≤ ((n+1)^2-1)^4 := (quarter_score_le_iff _ 3591).mpr lo
  exact HalfTable.Packed.replay_sound theta root (left := A) large (by decide)
    score (by decide) (by decide) checked

/-- The two whole binary-height cells under the exact archived physical
lane readouts and the actual analytic marked bounds. -/
theorem holdsAt_of_bounds (theta : Theta4) {n h : ℕ}
    (height : h = 3591 ∨ h = 3592) (lo : 2^h ≤ (n+1)^2-1)
    (hi : (n+1)^2-1 < 2^(h+1)) {t : Table}
    (table : ∀ A ∈ ({n^2,n*(n+1)}:Finset ℕ), Bounds offset n A width (quarterPrefix Z) t)
    (rough : roughWord ≤ scale-t false offset) (top : topLane t ≤ topWord)
    (main : ∀ A ∈ ({n^2,n*(n+1)}:Finset ℕ),
      (scale:ℝ)*markMass n A Z split ≤ (analyticWord h:ℝ)*Y*halfTableVolume n Z) :
    HoldsAt n := by
  have choice : parameters h (cap h) := by
    rcases height with rfl | rfl
    · exact Or.inl ⟨rfl,rfl⟩
    · exact Or.inr ⟨rfl,Or.inr rfl⟩
  have scoreHi : ((n+1)^2-1)^4 ≤ 2^(cap h) := by
    rw [cap,Nat.mul_comm 4,pow_mul]
    exact Nat.pow_le_pow_left hi.le 4
  exact holdsAt_of_score_bounds theta height (pilot_parameters choice) lo scoreHi table rough top
    (margin_pos choice) main

/-- Transfer any admissible score cap above height 3592 when the marked
word leaves a strictly positive pair-free margin. -/
theorem holdsAt_high_of_mark_word (theta : Theta4) {n j mark : ℕ}
    (scores : 2*Y ≤ j ∧ j < 3*Y ∧ j ≤ Z+2*Y)
    (lo : 2^3592 ≤ (n+1)^2-1) (hi : ((n+1)^2-1)^4 < 2^j) {t : Table}
    (table : ∀ A ∈ ({n^2,n*(n+1)}:Finset ℕ), Bounds offset n A width (quarterPrefix Z) t)
    (rough : roughWord ≤ scale-t false offset) (top : topLane t ≤ topWord)
    (positive : 0 < marginWord j mark)
    (main : ∀ A ∈ ({n^2,n*(n+1)}:Finset ℕ),
      (scale:ℝ)*markMass n A Z split ≤ (mark:ℝ)*Y*halfTableVolume n Z) : HoldsAt n :=
  holdsAt_of_score_bounds theta (Or.inr rfl) scores lo hi.le table rough top positive main

/-- Transfer the high quarter-height cell with any verified marked word
that leaves a strictly positive pair-free margin. -/
theorem holdsAt_narrow_of_mark_word (theta : Theta4) {n mark : ℕ}
    (lo : 2^3592 ≤ (n+1)^2-1) (hi : ((n+1)^2-1)^4 < 2^14369) {t : Table}
    (table : ∀ A ∈ ({n^2,n*(n+1)}:Finset ℕ), Bounds offset n A width (quarterPrefix Z) t)
    (rough : roughWord ≤ scale-t false offset) (top : topLane t ≤ topWord)
    (positive : 0 < marginWord 14369 mark)
    (main : ∀ A ∈ ({n^2,n*(n+1)}:Finset ℕ),
      (scale:ℝ)*markMass n A Z split ≤ (mark:ℝ)*Y*halfTableVolume n Z) : HoldsAt n :=
  holdsAt_high_of_mark_word theta (by decide) lo hi table rough top positive main

/-- The actual quarter-height interval [3592,3592.25) uses the same
mark and cofactor words and its own larger margin. -/
theorem holdsAt_narrow_of_bounds (theta : Theta4) {n : ℕ}
    (lo : 2^3592 ≤ (n+1)^2-1) (hi : ((n+1)^2-1)^4 < 2^14369) {t : Table}
    (table : ∀ A ∈ ({n^2,n*(n+1)}:Finset ℕ), Bounds offset n A width (quarterPrefix Z) t)
    (rough : roughWord ≤ scale-t false offset) (top : topLane t ≤ topWord)
    (main : ∀ A ∈ ({n^2,n*(n+1)}:Finset ℕ),
      (scale:ℝ)*markMass n A Z split ≤ (analyticWord 3592:ℝ)*Y*halfTableVolume n Z) :
    HoldsAt n :=
  holdsAt_narrow_of_mark_word theta lo hi table rough top
    (margin_pos (show parameters 3592 14369 from Or.inr ⟨rfl,Or.inl rfl⟩)) main

/-- Every point in the narrow pilot interval lies strictly below the
requested binary-logarithmic threshold. -/
theorem narrow_below_target {n : ℕ}
    (lo : 2^3592 ≤ (n+1)^2-1) (hi : ((n+1)^2-1)^4 < 2^14369) :
    Real.logb 2 (((n+1)^2-1:ℕ):ℝ) < 35923/10 := by
  have x : 0 < (n+1)^2-1 := (by positivity : 0 < (2:ℕ)^3592).trans_le lo
  have hs := (score_lt_iff_pow_lt x).mpr hi
  unfold score at hs
  norm_num only [Nat.cast_ofNat] at hs
  linarith only [hs]

/-- The narrow pilot lies below the starting point of the checked A6/A10 tail. -/
theorem narrow_before_checked_tail {n : ℕ}
    (hi : ((n+1)^2-1)^4 < 2^14369) : n < 4952*10^537 := by
  by_contra! tail
  have belowX : (4952*10^537 : ℕ)^2 ≤ (n+1)^2-1 := by
    rw [window_x]
    exact (Nat.pow_le_pow_left tail 2).trans (Nat.le_add_right _ _)
  have before : (2 : ℕ)^14369 ≤ ((4952*10^537 : ℕ)^2)^4 := by decide +kernel
  exact (not_lt_of_ge (before.trans (Nat.pow_le_pow_left belowX 4))) hi

end OppermannP2.DyadicBandNoPairs
