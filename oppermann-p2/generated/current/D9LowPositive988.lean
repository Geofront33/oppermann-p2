import JointPivotHarmonicActual988
import JointPivotHarmonicCertificate988
import JointPivotHarmonicCoordinates988
import JointPivotHarmonicSound988

/-! The same complete sinc estimate and one fixed two-loss certificate
give a pointwise count on the whole ray from height 988. -/
namespace OppermannP2.D9LowPositive988

open Finset Real LegendreP2
open LegendreP2.FullScore (Cell)
open LegendreP2.DyadicPrimeMass (Theta4)
open TentTailCount (reference logReference cutoff)
open TailHeight (height2)
open D9Ray1230Assembly (admissibleTerminal Chart nonemptyCuts)
open JointPivotHarmonicActual988 (lowBoxes boundary shortLimit)
open JointPivotHarmonicActual988 (weight weight_near_le weight_le_rho)
open JointPivotHarmonicMasks (rho shortSlot areaSlot rawDensity nearDensity areaDensity)
open JointPivotHarmonicNumeric988
open JointPivotNumeric1000 (le_rounded rounded_nonneg)
open scoped Classical

noncomputable section

abbrev heightAnchor : ℝ := 988

private theorem long_pos {n : ℕ} {terminal : ℕ → ℤ} {k : Cell} (height : 988 ≤ height2 n)
    (hit : k ∈ D9SplitChart.mainBoxes n boundary terminal) : 0 < k.1 := by
  have span := (mem_filter.mp (mem_filter.mp hit).1).2.1
  exact_mod_cast (show (0 : ℝ) < k.1 by linarith only [span,height])

private theorem rho_le_of_quote {n : ℕ} {x : Cell} {g : Bool×Bool} {bound : ℝ}
    (nn : 0 ≤ bound) (quote : rawDensity boundary heightAnchor n x g.2 ≤ bound) :
    rho boundary heightAnchor n x g ≤ bound :=
  (min_le_right _ _).trans (max_le nn quote)

private theorem shape_receipts (mode : Bool) {k l : ℕ} (hk : k < shortCells mode) (hl : l < nearCells) :
    let w := widthQ k l
    let code := shapeCode mode k l
    pair mode w ≤ pairWord mode code ∧
      JointPivotHarmonicNumeric988.norm mode (mass mode w) (bottom mode w) (top mode w) (longStart mode k l) ≤
        normWord mode code := by
  intro w code
  have ⟨inside,position⟩ := shape_coordinates mode hk hl
  let p := JointPivotColumnBand1000.lossRepresentative k l
  change shapePosition mode code = p at position
  have ⟨widthEq,longEq⟩ := shape_data mode k l
  have check := verified_shape mode code inside
  rw [position] at check
  change pair mode (widthQ p.1 p.2) ≤ pairWord mode code ∧
    JointPivotHarmonicNumeric988.norm mode (mass mode (widthQ p.1 p.2)) (bottom mode (widthQ p.1 p.2))
      (top mode (widthQ p.1 p.2)) (longStart mode p.1 p.2) ≤ normWord mode code at check
  rwa [←widthEq,←longEq] at check

private theorem paid_endpoint :
    JointPivotHarmonicEndpoint988.endpointCharge
      (JointPivotLossMoment1077.crossedMoment 24 (shortLimit false) (fun k l => (nearCost false k l:ℝ))
        (fun k => (areaCost false k:ℝ)) (1/2))
      (JointPivotLossMoment1077.crossedMoment 24 (shortLimit true) (fun k l => (nearCost true k l:ℝ))
        (fun k => (areaCost true k:ℝ)) (1/2)) ≤ 0.00354 := by
  have u := crossed_moment_le false
  have c := crossed_moment_le true
  simp only [nearCells,short_cells_eq] at u c
  unfold JointPivotHarmonicEndpoint988.endpointCharge
  calc
    _ ≤ 34.376*(momentCap false:ℝ)+0.07243*(momentCap true:ℝ) :=
      add_le_add (mul_le_mul_of_nonneg_left u (by norm_num)) (mul_le_mul_of_nonneg_left c (by norm_num))
    _ ≤ _ := by norm_num [momentCap]

private theorem actual_quote {n s : ℕ} {terminal : ℕ → ℤ} {x : Cell}
    (theta : Theta4) (height : 988 ≤ height2 n) (large : 3 ≤ cutoff n)
    (choices : admissibleTerminal n terminal) (hit : x ∈ lowBoxes n terminal)
    (chart : Chart n) (retained : PivotRectangleSupport.RetainsTests n s boundary terminal x (nonemptyCuts (chart x s)))
    (mode : Bool) :
    let k := shortSlot boundary n x mode
    let l := areaSlot n x
    weight n s terminal x chart mode ≤
      if k < shortLimit mode then (if l < 24 then (nearCost mode k l:ℝ) else (areaCost mode k:ℝ)) else 1/2 := by
  intro k l
  have li : 0 < x.1 := long_pos height (mem_filter.mp hit).1
  by_cases short : k < shortLimit mode
  · rw [ite_eq_left short]
    have kK : k < shortCells mode := by simpa only [short_cells_eq] using short
    by_cases near : l < 24
    · rw [ite_eq_left near]
      let w := widthQ k l
      let W := mass mode w
      let code := shapeCode mode k l
      let Q := PivotHarmonicMesh32.profile (nearProfileSlot mode k l)
      let fee : ℝ := (pairWord mode code:ℝ)*(Q:ℝ)
      have ⟨pairCheck,normCheck⟩ := shape_receipts mode kK (show l<nearCells from near)
      have Q0 : 0 ≤ (Q:ℝ) := PivotHarmonicMesh32.profile_nonneg _
      have density := near_quote height mode short l
      have quote : nearDensity boundary heightAnchor n mode k l ≤ fee := by
        refine density.trans ?_
        push_cast
        exact mul_le_mul_of_nonneg_right (Rat.cast_le.mpr pairCheck) Q0
      have pair0 : 0 ≤ pairWord mode code := by unfold pairWord; positivity
      have rhoCap := rho_le_of_quote (n:=n) (x:=x) (g:=(false,mode))
        (show 0 ≤ fee from mul_nonneg (Rat.cast_nonneg.mpr pair0) Q0) (by
          change (if k < shortLimit mode then
            (if l < 24 then nearDensity boundary heightAnchor n mode k l else areaDensity boundary heightAnchor n mode k)
            else 1/2) ≤ fee
          rwa [ite_eq_left short,ite_eq_left near])
      have math := weight_near_le theta height large choices li chart retained mode (near_log_legal mode short l)
        (mass_quote mode short l) rhoCap
      have N := (norm_quote mode k l short).trans (Rat.cast_le.mpr normCheck)
      have fee0 : 0 ≤ fee := mul_nonneg (Rat.cast_nonneg.mpr pair0) Q0
      refine math.trans ((mul_le_mul_of_nonneg_right N fee0).trans ?_)
      unfold nearCost
      apply le_rounded (by
        have t : 0 ≤ (normWord mode code:ℝ) := by unfold normWord; positivity
        positivity)
      push_cast
      change (normWord mode code:ℝ)*fee ≤ _
      unfold fee
      linarith only [show (normWord mode code:ℝ)*((pairWord mode code:ℝ)*(Q:ℝ)) =
        (pairWord mode code:ℝ)*(Q:ℝ)*(normWord mode code:ℝ) by ring]
    · rw [ite_eq_right near]
      have ⟨codeOk,position⟩ := area_shape_at mode kK
      have shape := verified_shape mode k codeOk
      rw [position] at shape
      have pairCheck : pair mode (wideWidth k) ≤ pairWord mode k := by
        have pairPart : pair mode (widthQ k 0) ≤ pairWord mode k := shape.1
        simpa only [width_at_area] using pairPart
      let Q := PivotHarmonicMesh32.profile (areaProfileSlot mode k)
      let fee : ℝ := (pairWord mode k:ℝ)*(Q:ℝ)
      have Q0 : 0 ≤ (Q:ℝ) := PivotHarmonicMesh32.profile_nonneg _
      have pair0 : 0 ≤ pairWord mode k := by unfold pairWord; positivity
      have fee0 : 0 ≤ fee := mul_nonneg (Rat.cast_nonneg.mpr pair0) Q0
      have quote : areaDensity boundary heightAnchor n mode k ≤ fee := by
        refine (area_quote_raw height mode short).trans ?_
        push_cast
        exact mul_le_mul_of_nonneg_right (Rat.cast_le.mpr pairCheck) Q0
      have rhoCap := rho_le_of_quote (n:=n) (x:=x) (g:=(false,mode)) fee0 (by
        change (if k < shortLimit mode then
          (if l < 24 then nearDensity boundary heightAnchor n mode k l else areaDensity boundary heightAnchor n mode k)
          else 1/2) ≤ fee
        rwa [ite_eq_left short,ite_eq_right near])
      refine (weight_le_rho height large li chart mode).trans (rhoCap.trans ?_)
      exact le_rounded fee0 (by push_cast; exact le_rfl)
  · rw [ite_eq_right short]
    exact (weight_le_rho height large li chart mode).trans (min_le_left _ _)

/-- Actual low-long row and column masks and their paid positive error. -/
def low_positive {n A B : ℕ} (theta : Theta4) (hn : 2 ≤ n) (height : 988 ≤ height2 n)
    (large : 3 ≤ cutoff n) {terminal : ℕ → ℤ} (choices : admissibleTerminal n terminal)
    (chart : Chart n) (retained : ∀ k s, PivotRectangleSupport.RetainsTests n s boundary terminal k
      (nonemptyCuts (chart k s))) : JointPivotActual1000.LowPositiveAt n A B boundary 0.00354 terminal chart := by
  refine JointPivotHarmonicActual988.low_positive_from_quotes theta hn height large choices chart retained
    (fun mode k l => (nearCost mode k l:ℝ)) (fun mode k => (areaCost mode k:ℝ))
    (fun _ _ _ => Rat.cast_nonneg.mpr (rounded_nonneg _)) (fun _ _ => Rat.cast_nonneg.mpr (rounded_nonneg _)) ?_
    paid_endpoint
  intro s k hit mode
  exact actual_quote theta height large choices hit chart (retained k s) mode

#print axioms low_positive

end
end OppermannP2.D9LowPositive988
