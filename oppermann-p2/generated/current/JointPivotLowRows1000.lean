import JointPivotMasks1000
import JointPivotAreaTail1000

/-! One density for every low-long row mask. Empty groups require no
geometric conditions. Passing groups use the actual two loss coordinates. -/

namespace OppermannP2.JointPivotLowRows1000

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
open JointPivotPhysical1077 (degree suffixDegree areaLoss roundingSlope chargeSlack quotientLog)
open JointPivotPhysical1000 JointPivotPrimeMass JointPivotRowDensity1000
open JointPivotSmoothRatio1000 JointPivotAreaTail1000 JointPivotMasks1000
open private branch_constants from JointPivotSmoothRatio1000
open scoped Classical

noncomputable section

def shortLossSlot (n : ℕ) (x : Cell) (mode : Bool) : ℕ :=
  ⌊shortLoss mode (height2 n) x.2⌋₊

def areaLossSlot (n : ℕ) (x : Cell) : ℕ :=
  ⌊areaLoss (height2 n) x⌋₊

def nearDensity (n : ℕ) (mode : Bool) (k l : ℕ) : ℝ :=
  (PivotMesh321000.profile (meshSlot mode k l):ℝ)*
    sharpTriangle (degree mode) (center mode*logReference n) (logLower n mode k l)

def areaDensity (n : ℕ) (mode : Bool) (k : ℕ) : ℝ :=
  (PivotMesh321000.profile (areaSlot mode k):ℝ)*
    sharpTriangle (degree mode) (center mode*logReference n) (looseLogLower n mode k)

def rawDensity (n : ℕ) (x : Cell) (mode : Bool) : ℝ :=
  let k := shortLossSlot n x mode
  let l := areaLossSlot n x
  if k < shortLimit mode then
    if l < 24 then nearDensity n mode k l else areaDensity n mode k
  else 1/2

def rho (n : ℕ) (x : Cell) (g : Bool×Bool) : ℝ :=
  min (1/2) (max 0 (rawDensity n x g.2))

theorem rho_bounds (n : ℕ) (x : Cell) (g : Bool×Bool) : 0 ≤ rho n x g ∧ rho n x g ≤ 1 := by
  unfold rho
  exact ⟨le_min (by norm_num) (le_max_left _ _),(min_le_left _ _).trans (by norm_num)⟩

theorem rho_le_of_quote {n : ℕ} {x : Cell} {g : Bool×Bool} {bound : ℝ}
    (nn : 0 ≤ bound) (quote : rawDensity n x g.2 ≤ bound) : rho n x g ≤ bound :=
  (min_le_right _ _).trans (max_le nn quote)

def passingCols (n s : ℕ) (terminal : ℕ → ℤ) (x : Cell) (chart : Chart n) (g : Bool×Bool) : Finset ℕ :=
  (group n (nonemptyColumns n boundary terminal x) g).filter fun c =>
    ∃ m ∈ tailRowsAt n boundary terminal x, testsAt n s boundary terminal (chart x s) m c

theorem cols_subset (n s : ℕ) (terminal : ℕ → ℤ) (x : Cell) (chart : Chart n) (g : Bool×Bool) :
    passingCols n s terminal x chart g ⊆ group n (nonemptyColumns n boundary terminal x) g :=
  filter_subset _ _

theorem inactive_col {n A B s : ℕ} {terminal : ℕ → ℤ} {x : Cell} (chart : Chart n) (g : Bool×Bool)
    {m c : ℕ} (hm : m∈tailRowsAt n boundary terminal x)
    (hc : c∈group n (nonemptyColumns n boundary terminal x) g) (outside : c∉passingCols n s terminal x chart g) :
    payoffAt n A B s boundary terminal (chart x s) m c = 0 := by
  unfold payoffAt
  apply ite_eq_right
  intro passed
  exact outside (mem_filter.mpr ⟨hc,m,hm,passed⟩)

/-- Passing a retained test forces both losses nonnegative, including
the charge rounding that was paid in the joint width estimate. -/
theorem passing_losses_nonneg {n s : ℕ} {terminal : ℕ → ℤ} {x : Cell}
    (height : 1000 ≤ height2 n) (large : 3 ≤ cutoff n) (choices : admissibleTerminal n terminal)
    (chart : Chart n) (retained : PivotRectangleSupport.RetainsTests n s boundary terminal x
      (nonemptyCuts (chart x s))) (g : Bool×Bool)
    (active : (passingRows n s terminal x chart g).Nonempty) :
    0 ≤ shortLoss g.2 (height2 n) x.2 ∧ 0 ≤ areaLoss (height2 n) x := by
  obtain ⟨m,hm⟩ := active
  obtain ⟨rowMem,c,col,pass⟩ := mem_filter.mp hm
  have frame := mem_filter.mp col
  have cs : c ∈ tailColsAt n boundary terminal x false :=
    (mem_inter.mp (columns_witnessed frame.1)).1
  have mode : suffixMode n c = g.2 := congrArg Prod.snd frame.2
  obtain ⟨rest,data⟩ := stopped_row retained height (height2_log n).symm
    large choices rowMem cs pass
  let D := chargeSlack n m c rest
  let F := shortLoss g.2 (height2 n) x.2
  let Z := areaLoss (height2 n) x
  let ν := degree g.2
  have d0 : 0 ≤ D := (le_max_left _ _).trans data.slackLower
  have z0 : 0 ≤ Z*log 2 := d0.trans data.slackUpper
  have lp : 0 < log (2:ℝ) := log_pos (by norm_num)
  have vp : 0 < ν := (branch_constants g.2).1
  have stop := data.pivotFloor
  have head := data.headCeil
  have order := (data.bandOrder (headPrime m) List.mem_cons_self).1
  rw [mode] at stop head
  change center g.2*logReference n-F*log 2+D ≤ eulerCharge (pivotPrime m) at stop
  change eulerCharge (headPrime m) ≤ center g.2*logReference n+ν*(F*log 2-D) at head
  have gap : 0 ≤ (ν+1)*(F*log 2-D) := by nlinarith only [stop,head,order]
  have gap' : 0 ≤ F*log 2-D := nonneg_of_mul_nonneg_right gap (by positivity : 0 < ν+1)
  have short : 0 ≤ F*log 2 := by linarith only [gap',d0]
  exact ⟨nonneg_of_mul_nonneg_left short lp,nonneg_of_mul_nonneg_left z0 lp⟩

private theorem loss_slots {n : ℕ} {x : Cell} {mode : Bool}
    (shortNN : 0 ≤ shortLoss mode (height2 n) x.2) (areaNN : 0 ≤ areaLoss (height2 n) x) :
    ((shortLossSlot n x mode:ℕ):ℝ) ≤ shortLoss mode (height2 n) x.2 ∧
    shortLoss mode (height2 n) x.2 ≤ (shortLossSlot n x mode:ℝ)+1 ∧
    (areaLossSlot n x:ℝ) ≤ areaLoss (height2 n) x ∧
    areaLoss (height2 n) x ≤ (areaLossSlot n x:ℝ)+1 :=
  ⟨Nat.floor_le shortNN,(Nat.lt_floor_add_one _).le,
    Nat.floor_le areaNN,(Nat.lt_floor_add_one _).le⟩

/-- Every retained long column has an actual passing short row in the
same loss cell. This is the support used by the long norm estimate. -/
theorem read_cols {n s : ℕ} {terminal : ℕ → ℤ} {x : Cell}
    (height : 1000 ≤ height2 n) (large : 3 ≤ cutoff n) (choices : admissibleTerminal n terminal)
    (chart : Chart n) (retained : PivotRectangleSupport.RetainsTests n s boundary terminal x
      (nonemptyCuts (chart x s))) (g : Bool×Bool)
    {c : ℕ} (hc : c∈passingCols n s terminal x chart g) :
    suffixMode n c = g.2 ∧ ∃ m rest, m∈passingRows n s terminal x chart g ∧
      NearRow n m c (height2 n) x (shortLossSlot n x g.2) (areaLossSlot n x) rest := by
  obtain ⟨col,m,hm,pass⟩ := mem_filter.mp hc
  have mr : m∈passingRows n s terminal x chart g := mem_filter.mpr ⟨hm,c,col,pass⟩
  have frame := mem_filter.mp col
  have cs : c ∈ tailColsAt n boundary terminal x false :=
    (mem_inter.mp (columns_witnessed frame.1)).1
  have mode : suffixMode n c = g.2 := congrArg Prod.snd frame.2
  obtain ⟨shortNN,areaNN⟩ := passing_losses_nonneg height large choices chart retained g ⟨m,mr⟩
  obtain ⟨shortLo,shortHi,areaLo,areaHi⟩ := loss_slots shortNN areaNN
  obtain ⟨rest,geom⟩ := passing_near_row retained height (height2_log n).symm
    large choices hm cs pass (by rwa [mode]) (by rwa [mode]) areaLo areaHi
  exact ⟨mode,m,rest,mr,geom⟩

theorem harmonic_bound {n s : ℕ} {terminal : ℕ → ℤ} {x : Cell}
    (theta : Theta4) (height : 1000 ≤ height2 n) (large : 3 ≤ cutoff n)
    (choices : admissibleTerminal n terminal) (hit : x∈mainBoxes n boundary terminal)
    (chart : Chart n) (retained : PivotRectangleSupport.RetainsTests n s boundary terminal x
      (nonemptyCuts (chart x s))) (g : Bool×Bool) :
    NarrowBandEnergy.harmonic (passingRows n s terminal x chart g) ≤ rho n x g := by
  let R := passingRows n s terminal x chart g
  let k := shortLossSlot n x g.2
  let l := areaLossSlot n x
  have rowsSub := rows_subset n s terminal x chart g
  have jPos : 0 < x.2 := (by decide : 0 < 4).trans_le (main_boxes_short hit)
  have ordinary := odd_harmonic_half large rowsSub jPos
  apply le_min ordinary
  by_cases active : R.Nonempty
  · obtain ⟨shortNN,areaNN⟩ := passing_losses_nonneg height large choices chart retained g active
    obtain ⟨shortLo,shortHi,areaLo,areaHi⟩ := loss_slots shortNN areaNN
    have geom := read_rows height large choices chart retained g shortLo shortHi areaLo areaHi
    have anchor : 1000*log 2 ≤ logReference n := by
      rw [←height2_log]
      exact mul_le_mul_of_nonneg_right height (log_nonneg (by norm_num))
    have raw : NarrowBandEnergy.harmonic R ≤ rawDensity n x g.2 := by
      unfold rawDensity
      change _ ≤ if k < shortLimit g.2 then
        if l < 24 then nearDensity n g.2 k l else areaDensity n g.2 k else 1/2
      by_cases kn : k < shortLimit g.2
      · by_cases ln : l < 24
        · rw [ite_eq_left kn,ite_eq_left ln]
          exact near_harmonic theta large anchor kn rowsSub geom
        · rw [ite_eq_left kn,ite_eq_right ln]
          exact area_tail_harmonic theta large anchor kn rowsSub geom
      · rw [ite_eq_right kn]
        exact ordinary
    exact raw.trans (le_max_right _ _)
  · change NarrowBandEnergy.harmonic R ≤ _
    rw [Finset.not_nonempty_iff_eq_empty.mp active]
    exact (by simp [NarrowBandEnergy.harmonic] : NarrowBandEnergy.harmonic ∅ = 0).le.trans
      (le_max_left _ _)

#print axioms passing_losses_nonneg
#print axioms inactive_col
#print axioms read_cols
#print axioms harmonic_bound

end
end OppermannP2.JointPivotLowRows1000
