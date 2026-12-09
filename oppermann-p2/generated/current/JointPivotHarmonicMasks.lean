import JointPivotHarmonicRatio
import D9SplitFold
import D9NonemptyIdentity1077

/-! Actual short rows and long columns of the same retained test,
with both loss coordinates read once for either pivot parity. -/

namespace OppermannP2.JointPivotHarmonicMasks

open Finset Real
open LegendreP2.FullScore (Cell)
open LegendreP2.DyadicPrimeMass (Theta4)
open TentTailCount (logReference cutoff)
open TailHeight (height2 height2_log)
open ShiftedTailTransport (tailColsAt tailRowsAt testsAt payoffAt label headPrime pivotPrime)
open HeadTailPhysicalCuts (suffixMode)
open ScoreSievePhysicalFootprint (eulerCharge)
open D9Ray1230Assembly (Chart nonemptyCuts admissibleTerminal)
open D9SplitChart (mainBoxes main_boxes_short)
open D9NonemptyIdentity1077 (group)
open D9SplitFold (nonemptyColumns columns_witnessed)
open JointPivotPhysical1077 (degree areaLoss roundingSlope chargeSlack)
open JointPivotUniformPhysical (gap center shortLoss NearRow)
open JointPivotHarmonicRatio (slot looseSlot looseLower)
open JointPivotPrimeMass (sharpTriangle)
open JointPivotHarmonicRows (logLowerAt)
open private short_read_at from ShiftedTailTransport
open scoped Classical

noncomputable section

def shortSlot (b : ℝ) (n : ℕ) (x : Cell) (mode : Bool) : ℕ :=
  ⌊shortLoss b mode (height2 n) x.2⌋₊

def areaSlot (n : ℕ) (x : Cell) : ℕ := ⌊areaLoss (height2 n) x⌋₊

def shortLimit (b anchor : ℝ) (mode : Bool) : ℕ := ⌊center b mode*anchor-8⌋₊

def passingRows (n s : ℕ) (b : ℝ) (terminal : ℕ → ℤ) (x : Cell) (chart : Chart n)
    (g : Bool×Bool) : Finset ℕ :=
  (tailRowsAt n b terminal x).filter fun d =>
    ∃ c ∈ group n (nonemptyColumns n b terminal x) g, testsAt n s b terminal (chart x s) d c

def passingCols (n s : ℕ) (b : ℝ) (terminal : ℕ → ℤ) (x : Cell) (chart : Chart n)
    (g : Bool×Bool) : Finset ℕ :=
  (group n (nonemptyColumns n b terminal x) g).filter fun c =>
    ∃ d ∈ tailRowsAt n b terminal x, testsAt n s b terminal (chart x s) d c

theorem inactive_row {n A B s d c : ℕ} {b : ℝ} {terminal : ℕ → ℤ} {x : Cell}
    (chart : Chart n) (g : Bool×Bool) (hd : d ∈ tailRowsAt n b terminal x)
    (outside : d ∉ passingRows n s b terminal x chart g)
    (hc : c ∈ group n (nonemptyColumns n b terminal x) g) :
    payoffAt n A B s b terminal (chart x s) d c = 0 := by
  unfold payoffAt
  apply ite_eq_right
  intro pass
  exact outside (mem_filter.mpr ⟨hd,c,hc,pass⟩)

theorem inactive_col {n A B s d c : ℕ} {b : ℝ} {terminal : ℕ → ℤ} {x : Cell}
    (chart : Chart n) (g : Bool×Bool) (hc : c ∈ group n (nonemptyColumns n b terminal x) g)
    (outside : c ∉ passingCols n s b terminal x chart g) (hd : d ∈ tailRowsAt n b terminal x) :
    payoffAt n A B s b terminal (chart x s) d c = 0 := by
  unfold payoffAt
  apply ite_eq_right
  intro pass
  exact outside (mem_filter.mpr ⟨hc,d,hd,pass⟩)

theorem log_anchor {n : ℕ} {anchor : ℝ} (height : anchor ≤ height2 n) :
    anchor*log (2 : ℝ) ≤ logReference n := by
  rw [←height2_log]
  exact mul_le_mul_of_nonneg_right height (log_nonneg (by norm_num))

theorem log_one {n : ℕ} {anchor : ℝ} (A : 980 ≤ anchor) (height : anchor ≤ height2 n) :
    1 ≤ logReference n := by
  have floor := log_anchor ((A.trans height) : 980 ≤ height2 n)
  linarith only [floor,Real.log_two_gt_d9]

private theorem losses {n d c : ℕ} {b : ℝ} {x : Cell} {rest : List ℕ} {mode : Bool}
    (data : JointPivotUniformPhysical.StoppedRow n d c b (height2 n) x rest)
    (style : suffixMode n c = mode) :
    0 ≤ shortLoss b mode (height2 n) x.2 ∧ 0 ≤ areaLoss (height2 n) x := by
  let D := chargeSlack n d c rest
  let F := shortLoss b mode (height2 n) x.2
  let Z := areaLoss (height2 n) x
  let ν := degree mode
  have d0 : 0 ≤ D := (le_max_left _ _).trans data.slackLower
  have z0 : 0 ≤ Z*log 2 := d0.trans data.slackUpper
  have lp : 0 < log (2 : ℝ) := log_pos (by norm_num)
  have vp : 0 < ν := by cases mode <;> norm_num [ν,degree]
  have stop := data.pivotFloor
  have head := data.headCeil
  have order := (data.bandOrder (headPrime d) List.mem_cons_self).1
  rw [style] at stop head
  change center b mode*logReference n-F*log 2+D ≤ eulerCharge (pivotPrime d) at stop
  change eulerCharge (headPrime d) ≤ center b mode*logReference n+ν*(F*log 2-D) at head
  have fact : 0 ≤ (ν+1)*(F*log 2-D) := by nlinarith only [stop,head,order]
  have diff : 0 ≤ F*log 2-D := nonneg_of_mul_nonneg_right fact (by positivity : 0 < ν+1)
  exact ⟨nonneg_of_mul_nonneg_left (by linarith only [diff,d0]) lp,nonneg_of_mul_nonneg_left z0 lp⟩

theorem pair_data {n d c s : ℕ} {b anchor : ℝ} {terminal : ℕ → ℤ} {x : Cell}
    (A : 980 ≤ anchor) (height : anchor ≤ height2 n) (large : 3 ≤ cutoff n)
    (choices : admissibleTerminal n terminal) (chart : Chart n)
    (retained : PivotRectangleSupport.RetainsTests n s b terminal x (nonemptyCuts (chart x s)))
    (g : Bool×Bool) (hd : d ∈ tailRowsAt n b terminal x)
    (hc : c ∈ group n (nonemptyColumns n b terminal x) g)
    (pass : testsAt n s b terminal (chart x s) d c) :
    let k := shortSlot b n x g.2
    let l := areaSlot n x
    (0 ≤ shortLoss b g.2 (height2 n) x.2 ∧ 0 ≤ areaLoss (height2 n) x) ∧
      suffixMode n c = g.2 ∧ ∃ rest, NearRow n d c b anchor (height2 n) x k l rest := by
  intro k l
  have frame := mem_filter.mp hc
  have cs := (mem_inter.mp (columns_witnessed frame.1)).1
  have style : suffixMode n c = g.2 := congrArg Prod.snd frame.2
  have ap : 0 < anchor := (by norm_num : (0 : ℝ) < 980).trans_le A
  obtain ⟨rest,data⟩ := JointPivotUniformPhysical.stopped_row retained (log_one A height)
    (height2_log n).symm large choices hd cs pass
  obtain ⟨short,area⟩ := losses data style
  refine ⟨⟨short,area⟩,style,rest,?_⟩
  apply JointPivotUniformPhysical.near_of_stopped ap height (height2_log n).symm data
  · rw [style]
    exact Nat.floor_le short
  · rw [style]
    exact (Nat.lt_floor_add_one _).le
  · exact Nat.floor_le area
  · exact (Nat.lt_floor_add_one _).le

def nearDensity (b anchor : ℝ) (n : ℕ) (mode : Bool) (k l : ℕ) : ℝ :=
  (PivotHarmonicMesh32.profile (slot b anchor mode k l) : ℝ)*
    sharpTriangle (degree mode) (center b mode*logReference n) (logLowerAt b anchor n mode k l)

def areaDensity (b anchor : ℝ) (n : ℕ) (mode : Bool) (k : ℕ) : ℝ :=
  (PivotHarmonicMesh32.profile (looseSlot b anchor mode k) : ℝ)*
    sharpTriangle (degree mode) (center b mode*logReference n) (looseLower b anchor n mode k)

def rawDensity (b anchor : ℝ) (n : ℕ) (x : Cell) (mode : Bool) : ℝ :=
  let k := shortSlot b n x mode
  let l := areaSlot n x
  if k < shortLimit b anchor mode then
    if l < 24 then nearDensity b anchor n mode k l else areaDensity b anchor n mode k
  else 1/2

def rho (b anchor : ℝ) (n : ℕ) (x : Cell) (g : Bool×Bool) : ℝ :=
  min (1/2) (max 0 (rawDensity b anchor n x g.2))

theorem rho_bounds (b anchor : ℝ) (n : ℕ) (x : Cell) (g : Bool×Bool) :
    0 ≤ rho b anchor n x g ∧ rho b anchor n x g ≤ 1 :=
  ⟨le_min (by norm_num) (le_max_left _ _),(min_le_left _ _).trans (by norm_num)⟩

theorem room_of_short {b anchor : ℝ} {mode : Bool} {k : ℕ}
    (nonneg : 0 ≤ center b mode*anchor-8) (small : k < shortLimit b anchor mode) :
    8 ≤ center b mode*anchor-((k : ℝ)+1) := by
  have r : (k : ℝ)+1 ≤ (shortLimit b anchor mode : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt small
  have t : (shortLimit b anchor mode : ℝ) ≤ center b mode*anchor-8 := Nat.floor_le nonneg
  linarith only [r,t]

private theorem simple_harmonic {n : ℕ} {b : ℝ} {rows : Finset ℕ} {x : Cell}
    {terminal : ℕ → ℤ} (large : 3 ≤ cutoff n) (sub : rows ⊆ tailRowsAt n b terminal x)
    (short : 4 ≤ x.2) : NarrowBandEnergy.harmonic rows ≤ 1/2 := by
  let N := (2 : ℝ)^x.2
  have np : 0 < N := by unfold N; positivity
  have fitted (m : ℕ) (hm : m ∈ rows) : N ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2*N ∧ Odd m := by
    obtain ⟨_,box,odd,_⟩ := short_read_at large (sub hm)
    obtain ⟨lo,hi⟩ := mem_Ico.mp box
    unfold N
    exact ⟨by exact_mod_cast lo,by exact_mod_cast hi.le,odd⟩
  have cap := SmoothOddHarmonic.reciprocal_sum_le_min rows np (by linarith only [np]) fitted
  have scale : 16 ≤ N := by
    have h := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) short
    norm_num at h
    exact h
  have point := div_le_div_of_nonneg_left zero_le_one (by norm_num : (0 : ℝ) < 16) scale
  rw [log_mul (by norm_num) np.ne'] at cap
  exact cap.trans (by linarith only [cap,point,min_le_right (1 : ℝ) (1/N),Real.log_two_lt_d9])

theorem harmonic_bound {n s : ℕ} {b anchor : ℝ} {terminal : ℕ → ℤ} {x : Cell}
    (theta : Theta4) (A : 980 ≤ anchor) (height : anchor ≤ height2 n) (large : 3 ≤ cutoff n)
    (bg : b < 0.55) (round : roundingSlope*anchor ≤ 1)
    (choices : admissibleTerminal n terminal) (hit : x ∈ mainBoxes n b terminal)
    (chart : Chart n) (retained : PivotRectangleSupport.RetainsTests n s b terminal x
      (nonemptyCuts (chart x s))) (g : Bool×Bool)
    (nonneg : 0 ≤ center b g.2*anchor-8) :
    NarrowBandEnergy.harmonic (passingRows n s b terminal x chart g) ≤ rho b anchor n x g := by
  let R := passingRows n s b terminal x chart g
  let k := shortSlot b n x g.2
  let l := areaSlot n x
  have sub : R ⊆ tailRowsAt n b terminal x := filter_subset _ _
  have base := simple_harmonic large sub (main_boxes_short hit)
  apply le_min base
  have geom (m : ℕ) (hm : m ∈ R) :
      ∃ c rest,suffixMode n c = g.2 ∧ NearRow n m c b anchor (height2 n) x k l rest := by
    obtain ⟨hd,c,hc,pass⟩ := mem_filter.mp hm
    obtain ⟨_,style,rest,data⟩ := pair_data A height large choices chart retained g hd hc pass
    exact ⟨c,rest,style,data⟩
  change NarrowBandEnergy.harmonic R ≤ max 0 (rawDensity b anchor n x g.2)
  apply le_max_of_le_right
  unfold rawDensity
  change _ ≤ if k < shortLimit b anchor g.2 then
    if l < 24 then nearDensity b anchor n g.2 k l else areaDensity b anchor n g.2 k else 1/2
  by_cases ks : k < shortLimit b anchor g.2
  · rw [ite_eq_left ks]
    have room := room_of_short nonneg ks
    by_cases ls : l < 24
    · rw [ite_eq_left ls]
      exact JointPivotHarmonicRatio.near_harmonic theta large A (log_anchor height) bg round room sub geom
    · rw [ite_eq_right ls]
      exact JointPivotHarmonicRatio.area_harmonic theta large A (log_anchor height) round room sub geom
  · rwa [ite_eq_right ks]

#print axioms pair_data
#print axioms harmonic_bound

end
end OppermannP2.JointPivotHarmonicMasks
