import OppermannP2.Analytic.HeadTail.PrefixPacketAudit
import OppermannP2.Analytic.ScoreSieveShiftedMass

/-! Address and base-cap bounds for the actual shared-shift prefix sieve. -/

namespace OppermannP2.PrefixRank

open Finset Real TentTailCount ScoreSieveFirstLayer ScoreSievePhysical
open ScoreSievePhysicalAxes ScoreSievePhysicalPackets ScoreSieveWordMasks
open EulerScoreLaw (charge delta law constant scale terminal_upper law_entry prefixScore)
open ScoreSieveLevels (base gridLevel level_bounds)
open private left_ge_cutoff from OppermannP2.Analytic.ScoreSieveKeyCode
open scoped Classical

noncomputable section
set_option maxHeartbeats 500000

private theorem addRank_le_sum (x y : ℕ) : addRank x y ≤ x+y := by
  unfold addRank
  split <;> omega

/-- Every tested prime sees a preceding prefix contained in dropLast. -/
theorem rank_dropLast (terminal charge : ℕ→ℤ) (b : Bool) (xs : List ℕ) (T : ℕ)
    (endCap : ∀ p∈xs, (terminal p).toNat+1≤T) :
    rank terminal charge b xs ≤ score charge xs.dropLast+T := by
  induction xs generalizing b with
  | nil => simp [rank,score]
  | cons q ts ih =>
    have first := endCap q List.mem_cons_self
    cases ts with
    | nil =>
      cases b <;> simp [rank,score,addRank,first]
    | cons p ps =>
      rw [rank, max_le_iff]
      constructor
      · have h : (if b then (terminal q).toNat+1 else 0) ≤ T := by
          split <;> omega
        omega
      · have tail := ih (!b) (fun p hp => endCap p (List.mem_cons_of_mem q hp))
        have cap := (addRank_le_sum (charge q).toNat _).trans
          (Nat.add_le_add_left tail (charge q).toNat)
        simpa only [List.dropLast_cons_cons,score,List.map_cons,List.sum_cons,add_assoc] using cap

private theorem physical_sum (xs : List ℕ) :
    (xs.map PrefixPhysical.cost).sum = delta * (score charge xs:ℝ) := by
  induction xs with
  | nil => simp [score]
  | cons p ps ih =>
    simp only [List.map_cons,List.sum_cons,ih,PrefixPhysical.cost,score,Nat.cast_add]
    have h : (charge p:ℝ) = ((charge p).toNat:ℝ) := by simp [charge]
    rw [h]
    ring

private theorem dropLast_sum_le {xs : List ℝ} (hn : ∀ x∈xs, 0≤x) :
    xs.dropLast.sum≤xs.sum := by
  by_cases h : xs=[]
  · simp [h]
  · have h0 := List.dropLast_concat_getLast h
    have hm := hn _ (List.getLast_mem h)
    have hs := congrArg List.sum h0
    simp only [List.sum_append,List.sum_cons,List.sum_nil,add_zero] at hs
    linarith only [hm,hs]

/-- The actual Euler terminal score fits a lattice budget of floor(747L).
The extra unit in the rank is included. -/
theorem terminal_budget {n p : ℕ} {terminal : ℕ → ℤ}
    (theta : LegendreP2.DyadicPrimeMass.Theta4)
    (height : 1262 ≤ logReference n) (ordinary : p ∈ ordinarySet (reference n))
    (choice : ∃ w>0, (terminal p,w) ∈ law p) :
    (terminal p).toNat+1 ≤ ⌊747*logReference n⌋₊ := by
  let L := logReference n
  let V := Volume.sieveVolume (cutoff n)
  have vp : 0<V := Volume.sieveVolume_pos _
  have h1000 : 1000 ≤ L := by linarith only [height]
  have hd := mem_ordinarySet.mp ordinary
  obtain ⟨w,wp,wm⟩ := choice
  have vpLe : V ≤ EulerScoreLaw.left p := left_ge_cutoff hd.1 hd.2.2
  have terminalV : (terminal p:ℝ) < scale/V := (terminal_upper hd.1.one_lt wm wp).trans_le
    (div_le_div_of_nonneg_left (by norm_num) vp vpLe)
  have vol := volume_lower_at_1000 theta h1000
  have cBound : scale/V ≤ 746.66*L := by
    apply (div_le_iff₀ vp).mpr
    calc
      _ ≤ (746.66/(31/250))*(14/25) := by norm_num [scale,delta,constant]
      _ ≤ (746.66/(31/250))*(V*((31/250)*L)) :=
        mul_le_mul_of_nonneg_left vol.le (by norm_num)
      _ = _ := by ring
  have nn : 0 ≤ terminal p := (law_entry wm).1
  have castEq : (terminal p:ℝ) = ((terminal p).toNat:ℝ) := by
    exact_mod_cast (Int.toNat_of_nonneg nn).symm
  apply Nat.le_floor
  rw [Nat.cast_add,Nat.cast_one,←castEq]
  linarith only [height,terminalV,cBound]

/-- The short word rank is uniformly below the padding and the fully
shifted base cap. Only the local shortest-prefix rule is used; neither
disjointness nor the acceptance of the entire pair is required. -/
theorem short_rank_caps {n : ℕ} {terminal : ℕ→ℤ} {r c : List ℕ}
    (theta : LegendreP2.DyadicPrimeMass.Theta4)
    (height : 1262≤logReference n)
    (ord : ∀ p ∈ r, p ∈ ordinarySet (reference n))
    (choices : ∀ p ∈ r, ∃ w>0, (terminal p,w) ∈ law p)
    (selector : PrefixSplit.takeTo (0.0875*logReference n)
      ((r++c).map PrefixPhysical.cost) = r.map PrefixPhysical.cost)
    (checked : Bool) :
    rank terminal charge checked r+1<addrSize n ∧
      rank terminal charge checked r+2*(ScoreSieveShiftedMass.shiftWidth (logReference n)-1)≤levelMax n := by
  let L := logReference n
  have ht : 0 < 0.0875*L := by linarith only [height]
  have pre : (r.map PrefixPhysical.cost).dropLast.sum < 0.0875*L := by
    rcases (PrefixPacket.selector_local ht r c).mp selector with h | h
    · exact h.1
    · apply lt_of_le_of_lt (dropLast_sum_le ?_) h.1
      intro x hx
      obtain ⟨p,_,rfl⟩ := List.mem_map.mp hx
      unfold PrefixPhysical.cost charge
      push_cast
      positivity
  have preBound : (score charge r.dropLast:ℝ) ≤ 175*L := by
    rw [←List.map_dropLast, physical_sum] at pre
    norm_num [delta] at pre
    linarith only [pre]
  have endN := rank_dropLast terminal charge checked r ⌊747*L⌋₊
    (fun p hp => terminal_budget theta height (ord p hp) (choices p hp))
  have floorBound : (⌊747*L⌋₊:ℝ) ≤ 747*L := Nat.floor_le (by linarith only [height])
  have rankBound : (rank terminal charge checked r:ℝ) ≤ 922*L := by
    have h : (rank terminal charge checked r:ℝ) ≤ (score charge r.dropLast:ℝ)+(⌊747*L⌋₊:ℝ) := by
      exact_mod_cast endN
    linarith only [h,preBound,floorBound]
  constructor
  · change rank terminal charge checked r+1<⌈1104*L⌉₊
    apply Nat.lt_ceil.mpr
    push_cast
    linarith only [height,rankBound]
  · have floorShift : (⌊L⌋₊:ℝ) ≤ L := Nat.floor_le (by linarith only [height])
    have baseFloor := (level_bounds (show 0≤0.55*L from by linarith only [height])).1
    have baseFloor' : 1100*L-1 < (levelMax n:ℝ) := by
      change 0.55*L-delta < (gridLevel (0.55*L):ℝ)*delta at baseFloor
      unfold levelMax base
      rw [show ScoreSieveMarked.grossHeight = (0.55:ℝ) by norm_num [ScoreSieveMarked.grossHeight]]
      norm_num [delta] at baseFloor
      linarith only [baseFloor]
    unfold ScoreSieveShiftedMass.shiftWidth
    simp only [Nat.add_sub_cancel]
    have h : (rank terminal charge checked r:ℝ)+2*(⌊L⌋₊:ℝ) ≤ (levelMax n:ℝ) := by
      linarith only [rankBound,floorShift,baseFloor',height]
    exact_mod_cast h

/-- In the actual shared-shift base packet, the row's test drops out of
the CDF by the shortest-prefix bound. The column sentinel is unchanged. -/
theorem average_base_of_selected {n m c bound : ℕ} {terminal : ℕ→ℤ} {parity : Bool}
    (theta : LegendreP2.DyadicPrimeMass.Theta4)
    (height : 1262≤logReference n) (hr : rowOK n m)
    (choice : ∀ p∈ordinarySet (reference n), ∃ w>0, (terminal p,w) ∈ law p)
    (selector : PrefixSplit.takeTo (0.0875*logReference n)
      ((rowWord m++columnWord n c).map PrefixPhysical.cost) =
        (rowWord m).map PrefixPhysical.cost)
    (bParity : LegendreP2.NestedGeometry.«after» false (rowWord m) = parity)
    (hscores : ∀ p ∈ rowWord m ++ columnWord n c, 0 ≤ charge p ∧ 0 ≤ terminal p)
    (hbound : score charge (rowWord m) ≤ bound) :
    let W := ScoreSieveShiftedMass.shiftWidth (logReference n)
    (W:ℂ)⁻¹^2 * ∑ u ∈ range W, ∑ v ∈ range W,
       frontLevels n terminal false parity (fun _ => levelMax n-(u+v)) m c =
      (ScoreSievePrefixCoupon.cdf W ((levelMax n:ℤ) -
        ((score charge (rowWord m):ℤ)+PrefixPacket.suffixRead bound terminal parity
          (columnWord n c))) : ℂ) := by
  dsimp only
  have hRank := (short_rank_caps theta height (fun _ h => row_word_prime hr h)
    (fun p hp => choice p (row_word_prime hr hp)) selector false).2
  have room : 2*(ScoreSieveShiftedMass.shiftWidth (logReference n)-1)≤levelMax n := by omega
  rw [PrefixPacket.average_front_levels (le_refl _) room bParity hscores hbound,
    PrefixPacket.cdf_remove_prefix]
  have hRank' : (rank terminal charge false (rowWord m):ℤ) +
      (2*(ScoreSieveShiftedMass.shiftWidth (logReference n)-1):ℕ) ≤ (levelMax n:ℤ) := by
    exact_mod_cast hRank
  omega

/-- The actual marked cap admits every shift in the shared average. -/
theorem marked_shift_fits {L : ℝ} {p : ℕ} (height : 1262≤L)
    (hp : p∈markedPrimes L) :
    2*(ScoreSieveShiftedMass.shiftWidth L-1) ≤ ScoreSieveLevels.marked L p ∧
      ScoreSieveLevels.marked L p ≤ base L := by
  have lp : 0<L := by linarith only [height]
  obtain ⟨pp,_,hp'⟩ := mem_markedPrimes.mp hp
  have hlog := (Real.log_lt_iff_lt_exp (Nat.cast_pos.mpr pp.pos)).mpr hp'
  have hi : Real.log p/L ≤ ScoreSieveMarked.lastHeight :=
    (div_le_iff₀ lp).mpr hlog.le
  have e : (13/1000:ℝ) ≤ ScoreSieveLevels.markedExponent (Real.log p/L) := by
    apply le_min <;> norm_num at hi ⊢ <;> linarith only [hi]
  have em := mul_le_mul_of_nonneg_right e lp.le
  have lower := (level_bounds (show 0≤ScoreSieveLevels.markedExponent (Real.log p/L)*L from
    by linarith only [em,height])).1
  have lower' : 26*L-1 < (ScoreSieveLevels.marked L p:ℝ) := by
    unfold ScoreSieveLevels.marked
    norm_num [delta] at lower
    linarith only [em,lower]
  have floorShift : (⌊L⌋₊:ℝ) ≤ L := Nat.floor_le lp.le
  refine ⟨?_,ScoreSieveLevels.marked_le_base lp pp.one_lt.le⟩
  unfold ScoreSieveShiftedMass.shiftWidth
  simp only [Nat.add_sub_cancel]
  have h : 2*(⌊L⌋₊:ℝ) ≤ (ScoreSieveLevels.marked L p:ℝ) := by
    linarith only [floorShift,lower',height]
  exact_mod_cast h

#print axioms rank_dropLast
#print axioms terminal_budget
#print axioms short_rank_caps
#print axioms average_base_of_selected
#print axioms marked_shift_fits

end
end OppermannP2.PrefixRank
