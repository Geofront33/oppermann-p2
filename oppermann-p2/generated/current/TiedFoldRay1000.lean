import D9TiedFoldActual
import ShiftedWitnessedFoldScalar
import D9Ray1077Assembly

/-! A single endpoint pays the full quotient energy, including small
quotients. Both the diagonal and inverse moment use just occupied support. -/
namespace OppermannP2.TiedFoldRay1000

open Finset Real
open LegendreP2.DyadicPrimeMass (Theta4)
open LegendreP2.FullScore (Cell)
open D9Ray1230Assembly (Chart admissibleTerminal)
open D9Ray1077Assembly (radiusVolume)
open ScoreSieveShiftedMass (triangularMean shiftWidth)
open ShiftedTailTransport (witnessedTailColsAt comparisonAddressSize)
open ShiftedWitnessedFoldPaid (divisorMass32 divisorMass94)
open TentTailCount (logReference reference cutoff)
open TailHeight (height2 height2_log)
open ScoreSieveWordMasks (comparisonCost)
open ShiftedFoldPaid (foldedFee)
open ScoreSieveDyadicBudget (gross)
open ShiftedFoldAggregate (diagonalMultiplier positiveMultiplier inverseMultiplier)
open TiedFoldMoment800 (bodyAt diagonalCapAt positiveCapAt inverseCapAt)
open EulerScoreLaw (delta)
open PrefixCrossedMomentsAudit (dyad G)
open ShiftedFoldMoments (G_half G_quarter G_five_quarters G_three_halves)
open private dyad_pos G_pos dyad_add from OppermannP2.Analytic.HeadTail.PrefixCrossedMomentsAudit
open private folded_log_width from ShiftedFoldMoments
open private diagonalWidth multiplier_growth exp_half_delta from ShiftedWitnessedFoldScalar
open private dyad_bound from OppermannP2.Analytic.HeadTail.HeadTailLowScalarAudit

noncomputable section

private def diagonalRoot (h b : ℝ) : ℝ :=
  sqrt (8+log 2*((0.55*h+h/2+1)/2-b*h+G (1/2)))

abbrev mass32 : ℝ := divisorMass32
abbrev mass94 : ℝ := divisorMass94

private theorem address_fee {n : ℕ} {anchor : ℝ} (anchorPos : 0 < anchor) (anchorUpper : anchor ≤ 1000)
    (height : anchor ≤ height2 n) :
    let J := comparisonCost (comparisonAddressSize n)
    0 ≤ foldedFee J ∧ foldedFee J ≤ 213*(height2 n/anchor)^2 := by
  intro J
  let y := height2 n/anchor
  have y1 : 1 ≤ y := (one_le_div anchorPos).mpr height
  have yp : 0 < y := zero_lt_one.trans_le y1
  have positive : 0 < anchor*log 2 := by positivity
  have floor : (anchor:ℝ)*log 2 ≤ logReference n := by
    rw [←height2_log]
    exact mul_le_mul_of_nonneg_right height (log_nonneg (by norm_num))
  have size : (1104:ℝ)*(anchor*log 2)+4 ≤ 1000000 := by
    have upper := mul_le_mul_of_nonneg_right anchorUpper (log_nonneg (by norm_num : (1:ℝ)≤2))
    linarith only [upper,Real.log_two_lt_d9]
  have bound := ShiftedAddresses.padded_cost_growth positive floor size
  have scale : logReference n/(anchor*log 2)=y := by
    rw [←height2_log]
    unfold y
    field_simp [anchorPos.ne',ne_of_gt (log_pos (by norm_num : (1:ℝ)<2))]
  have domain : ShiftedAddresses.paddedSize n = comparisonAddressSize n := by
    unfold ShiftedAddresses.paddedSize comparisonAddressSize
    exact max_comm _ _
  rw [domain,scale] at bound
  have lower : (1:ℝ) ≤ comparisonAddressSize n :=
    (by norm_num : (1:ℝ) ≤ 1000000).trans (le_max_right _ _)
  have J0 : 0 ≤ J := by unfold J comparisonCost; positivity [log_nonneg lower]
  have inner : 2*J+1 ≤ 11.882*y := by linarith only [bound,y1]
  refine ⟨by unfold foldedFee; positivity,?_⟩
  unfold foldedFee
  calc
    _ ≤ 3.288*((5.441*y)*(11.882*y)) := by gcongr
    _ = (3.288*5.441*(11.882:ℝ))*y^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg y)

private theorem diagonal_geometry {h anchor b : ℝ} (anchorPos : 0 < anchor)
    (anchorUpper : anchor ≤ 1000) (height : anchor ≤ h) (splitLower : 0.442 ≤ b) :
    diagonalWidth h ≤ 61*(h/anchor) ∧ diagonalRoot h b ≤ 8.27*(h/anchor) := by
  let y := h/anchor
  have y1 : 1 ≤ y := (one_le_div anchorPos).mpr height
  have y0 : 0 ≤ y := zero_le_one.trans y1
  have hp : 0 ≤ h := anchorPos.le.trans height
  have eq : h=anchor*y := by unfold y; field_simp [anchorPos.ne']
  have hy : h ≤ 1000*y := eq.trans_le (mul_le_mul_of_nonneg_right anchorUpper y0)
  constructor
  · have plateau : HeadTailDiagonal.plateau 45 0.4949 h (0.55*h) ≤ 0.05*h+6.6 := by
      unfold HeadTailDiagonal.plateau
      apply max_le (by positivity)
      linarith only [folded_log_width]
    unfold diagonalWidth
    linarith only [plateau,G_three_halves,y1,hy]
  · have line : (0.55*h+h/2+1)/2-b*h+G (1/2) ≤ 87*y := by
      have bHeight := mul_le_mul_of_nonneg_right splitLower hp
      linarith only [y1,hy,G_half,bHeight]
    have ll : log 2 ≤ 0.69314719 := by linarith only [Real.log_two_lt_d9]
    have yy : y ≤ y^2 := by nlinarith only [mul_nonneg y0 (sub_nonneg.mpr y1)]
    unfold diagonalRoot
    apply sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    have bound := (mul_le_mul_of_nonneg_left line (log_nonneg (by norm_num : (1:ℝ)≤2))).trans
      (mul_le_mul_of_nonneg_right ll (show (0:ℝ) ≤ 87*y by positivity))
    change 8+log 2*((0.55*h+h/2+1)/2-b*h+G (1/2)) ≤ (8.27*y)^2
    nlinarith only [bound,yy,y1,y0]

private theorem multiplier_growth_at {h anchor : ℝ} (anchorPos : 0 < anchor)
    (anchorUpper : anchor ≤ 1000) (height : anchor ≤ h) :
    let y := h/anchor
    diagonalMultiplier h ≤ 794*y ∧ positiveMultiplier h ≤ 59670*y ∧ inverseMultiplier h ≤ 43730*y := by
  intro y
  have y0 : 0 ≤ y := div_nonneg (anchorPos.le.trans height) anchorPos.le
  have heq : h=anchor*y := by unfold y; field_simp [anchorPos.ne']
  have initial : diagonalMultiplier 1230 ≤ 950 ∧ positiveMultiplier 1230 ≤ 71456 ∧
      inverseMultiplier 1230 ≤ 52371 := by
    simpa only [div_self (by norm_num : (1230:ℝ) ≠ 0),mul_one] using multiplier_growth (h:=1230) le_rfl
  obtain ⟨D,P,I⟩ := initial
  have ratio : 0 ≤ anchor/1230*y := by positivity
  have ay := mul_le_mul_of_nonneg_right anchorUpper y0
  refine ⟨?_,?_,?_⟩
  · calc
      _ = diagonalMultiplier 1230*(anchor/1230*y) := by unfold diagonalMultiplier; rw [heq]; ring
      _ ≤ 950*(anchor/1230*y) := mul_le_mul_of_nonneg_right D ratio
      _ ≤ _ := by nlinarith only [ay,y0]
  · calc
      _ = positiveMultiplier 1230*(anchor/1230*y) := by unfold positiveMultiplier; rw [heq]; ring
      _ ≤ 71456*(anchor/1230*y) := mul_le_mul_of_nonneg_right P ratio
      _ ≤ _ := by nlinarith only [ay,y0]
  · calc
      _ = inverseMultiplier 1230*(anchor/1230*y) := by unfold inverseMultiplier; rw [heq]; ring
      _ ≤ 52371*(anchor/1230*y) := mul_le_mul_of_nonneg_right I ratio
      _ ≤ _ := by nlinarith only [ay,y0]

private def diagonalRate (b : ℝ) : ℝ := b/2-1/4
private def positiveRate (b : ℝ) : ℝ := (gross-b)/2-0.1
private def inverseRate (b : ℝ) : ℝ := -0.0625+3*(gross-b)/8

private def majorant (anchor b h : ℝ) : ℝ :=
  let y := h/anchor
  (7200*y^3)*dyad (diagonalRate b*h)+(11000*y)*dyad (-0.038*h)+
    (18000000*y^2)*dyad (positiveRate b*h)+(12*y)*dyad (inverseRate b*h)

private theorem body_growth {n : ℕ} {anchor b : ℝ} (anchorPos : 0 < anchor)
    (anchorUpper : anchor ≤ 1000) (height : anchor ≤ height2 n) (splitLower : 0.442 ≤ b) :
    bodyAt n b mass32 mass94 ≤ majorant anchor b (height2 n) := by
  let h := height2 n
  let y := h/anchor
  have y1 : 1 ≤ y := (one_le_div anchorPos).mpr height
  have y0 : 0 ≤ y := zero_le_one.trans y1
  have hp : 0 ≤ h := anchorPos.le.trans height
  have heq : h=anchor*y := by unfold y; field_simp [anchorPos.ne']
  have hy : h ≤ 1000*y := heq.trans_le (mul_le_mul_of_nonneg_right anchorUpper y0)
  let bandLength := max 0 ((3*(gross-b)/2-31/250)*h+1)
  have extra : bandLength ≤ 39*y := by
    have slope : 3*(gross-b)/2-31/250 ≤ 0.038 := by
      norm_num [gross]
      linarith only [splitLower]
    unfold bandLength
    exact max_le (by positivity) (by linarith only [mul_le_mul_of_nonneg_right slope hp,hy,y1])
  obtain ⟨diagCap,posCap,invCap⟩ := multiplier_growth_at anchorPos anchorUpper height
  obtain ⟨wide,root⟩ := diagonal_geometry anchorPos anchorUpper height splitLower
  have gc : 0 ≤ G (1/2) := (G_pos (by norm_num)).le
  have gq : 0 ≤ G (1/4) := (G_pos (by norm_num)).le
  have gf : 0 ≤ G (5/4) := (G_pos (by norm_num)).le
  have gcCap := G_half
  have gqCap := G_quarter
  have gfCap := G_five_quarters
  have diag0 : 0 ≤ diagonalWidth h :=
    add_nonneg (add_nonneg (le_max_left _ _) zero_le_one) (G_pos (s:=3/2) (by norm_num)).le
  have root0 : 0 ≤ diagonalRoot h b := sqrt_nonneg _
  have m32 : mass32 ≤ 0.00150941 := by norm_num [mass32]
  have m94 : mass94 ≤ 0.000000565811 := by norm_num [mass94]
  have m320 : 0 ≤ mass32 := by norm_num [mass32]
  have m940 : 0 ≤ mass94 := by norm_num [mass94]
  let DA := 3.464102*diagonalMultiplier h*mass32*diagonalWidth h*G (1/2)*diagonalRoot h b
  let PA := 10.392306*positiveMultiplier h*G (1/2)
  let IA := 41.03246*inverseMultiplier h*G (5/4)*G (1/4)
  have d : DA ≤ 7200*y^3 := by
    unfold DA
    calc
      _ ≤ 3.464102*(794*y)*0.00150941*(61*y)*3.41422*(8.27*y) := by gcongr
      _ ≤ _ := by nlinarith only [pow_nonneg y0 3]
  have pL : PA*(mass32*G (1/2)) ≤ 11000*y := by
    unfold PA
    calc
      _ ≤ 10.392306*(59670*y)*3.41422*(0.00150941*3.41422) := by gcongr
      _ ≤ _ := by nlinarith only [y0]
  have pH : PA*(0.21*exp (delta/2))*(bandLength) ≤ 18000000*y^2 := by
    unfold PA
    calc
      _ ≤ 10.392306*(59670*y)*3.41422*(0.21*1.000251)*(39*y) := by
        gcongr
        exact exp_half_delta
      _ ≤ _ := by nlinarith only [sq_nonneg y]
  have iL : IA*mass94 ≤ 12*y := by
    unfold IA
    calc
      _ ≤ 41.03246*(43730*y)*1.72548*6.2853*0.000000565811 := by gcongr
      _ ≤ _ := by nlinarith only [y0]
  have eq : bodyAt n b mass32 mass94 = DA*dyad (diagonalRate b*h)+
      PA*(mass32*G (1/2))*dyad (-0.038*h)+
      PA*(0.21*exp (delta/2))*bandLength*dyad (positiveRate b*h)+IA*mass94*dyad (inverseRate b*h) := by
    unfold bodyAt diagonalCapAt positiveCapAt inverseCapAt
    dsimp only [DA,PA,IA,diagonalWidth,diagonalRoot,h,bandLength,ShiftedFoldStripMoments.top]
    rw [show diagonalRate b*height2 n = -(height2 n)/4+b*height2 n/2 by unfold diagonalRate; ring,
      show -0.038*height2 n = -3*height2 n/8+0.275*height2 n+0.062*height2 n by ring,
      show positiveRate b*height2 n = -3*height2 n/8+0.275*height2 n+(gross-b)*height2 n/2 by
        unfold positiveRate; ring,
      show inverseRate b*height2 n = -3*height2 n/4+((5/4:ℝ)*(gross*height2 n)+
          (1/4:ℝ)*(3*(gross-b)/2*height2 n)) by unfold inverseRate; norm_num [gross]; ring]
    simp only [dyad_add]
    ring
  rw [eq]
  exact add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_right d (dyad_pos _).le) (mul_le_mul_of_nonneg_right pL (dyad_pos _).le))
    (mul_le_mul_of_nonneg_right pH (dyad_pos _).le))
    (mul_le_mul_of_nonneg_right iL (dyad_pos _).le)

private theorem decay_to_anchor {anchor h rate : ℝ} (lower : 988 ≤ anchor) (height : anchor ≤ h)
    (slow : rate ≤ -0.022) {k : ℕ} (power : k ≤ 5) :
    (h/anchor)^k*dyad (rate*h) ≤ dyad (rate*anchor) := by
  have apos : 0 < anchor := by linarith only [lower]
  have kR : (k:ℝ) ≤ 5 := by exact_mod_cast power
  have step : (k:ℝ)/anchor ≤ 5/988 :=
    (div_le_div_of_nonneg_right kR apos.le).trans
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) lower)
  have logCap : log 2*rate ≤ 0.6931471803*(-0.022) :=
    (mul_le_mul_of_nonneg_left slow (log_nonneg (by norm_num))).trans
      (mul_le_mul_of_nonpos_right Real.log_two_gt_d9.le (by norm_num))
  exact FeeWeightedInverse.anchored apos height k (by linarith only [step,logCap])

private def anchoredPrice (anchor b : ℝ) : ℝ :=
  (31/250:ℝ)/0.56*213*(7200*dyad (diagonalRate b*anchor)+11000*dyad (-0.038*anchor)+
    18000000*dyad (positiveRate b*anchor)+12*dyad (inverseRate b*anchor))

set_option maxHeartbeats 600000 in
private theorem normalized_body_at {n : ℕ} {anchor b cap : ℝ}
    (anchorLower : 988 ≤ anchor) (anchorUpper : anchor ≤ 1000) (height : anchor ≤ height2 n)
    (splitLower : 0.442 ≤ b) (splitUpper : b ≤ 0.4425) (price : anchoredPrice anchor b ≤ cap) :
    (31/250:ℝ)/0.56*foldedFee (comparisonCost (comparisonAddressSize n))*bodyAt n b mass32 mass94 ≤ cap := by
  let h := height2 n
  let y := h/anchor
  let J := comparisonCost (comparisonAddressSize n)
  have apos : 0 < anchor := by linarith only [anchorLower]
  obtain ⟨fee0,fee⟩ := address_fee apos anchorUpper height
  have hp : 0 ≤ h := apos.le.trans height
  have B0 : 0 ≤ majorant anchor b h := by
    unfold majorant
    positivity [dyad_pos (diagonalRate b*h),dyad_pos (-0.038*h),dyad_pos (positiveRate b*h),
      dyad_pos (inverseRate b*h)]
  have d := decay_to_anchor anchorLower height
    (rate:=diagonalRate b) (by unfold diagonalRate; linarith only [splitUpper]) (k:=5) (by decide)
  have pL := decay_to_anchor anchorLower height (rate:=-0.038) (by norm_num) (k:=3) (by decide)
  have pH := decay_to_anchor anchorLower height
    (rate:=positiveRate b) (by unfold positiveRate; norm_num [gross]; linarith only [splitLower]) (k:=4) (by decide)
  have iL := decay_to_anchor anchorLower height
    (rate:=inverseRate b) (by unfold inverseRate; norm_num [gross]; linarith only [splitLower]) (k:=3) (by decide)
  change (31/250:ℝ)/0.56*foldedFee J*bodyAt n b mass32 mass94 ≤ _
  calc
    _ ≤ (31/250:ℝ)/0.56*foldedFee J*majorant anchor b h :=
      mul_le_mul_of_nonneg_left (body_growth apos anchorUpper height splitLower) (by positivity)
    _ ≤ (31/250:ℝ)/0.56*(213*y^2)*majorant anchor b h :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left fee (by positivity)) B0
    _ = (31/250:ℝ)/0.56*213*(7200*(y^5*dyad (diagonalRate b*h))+
      11000*(y^3*dyad (-0.038*h))+18000000*(y^4*dyad (positiveRate b*h))+
      12*(y^3*dyad (inverseRate b*h))) := by unfold majorant y; ring
    _ ≤ anchoredPrice anchor b := by unfold anchoredPrice; gcongr
    _ ≤ _ := price

private theorem decayD_1000 : dyad (-0.02875*1000) ≤ 2.22e-9 :=
  dyad_bound (-28.75) 2.22e-9 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem decayPL_1000 : dyad (-0.038*1000) ≤ 3.65e-12 :=
  dyad_bound (-38) 3.65e-12 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem decayPH_1000 : dyad (-0.04625*1000) ≤ 1.20e-14 :=
  dyad_bound (-46.25) 1.20e-14 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem decayIL_1000 : dyad (-0.0221875*1000) ≤ 2.11e-7 :=
  dyad_bound (-22.1875) 2.11e-7 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem decayD_988 : dyad (-0.029*988) ≤ 2.38e-9 :=
  dyad_bound (-28.652) 2.38e-9 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem decayPL_988 : dyad (-0.038*988) ≤ 5.03e-12 :=
  dyad_bound (-37.544) 5.03e-12 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem decayPH_988 : dyad (-0.046*988) ≤ 2.14e-14 :=
  dyad_bound (-45.448) 2.14e-14 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem decayIL_988 : dyad (-0.022*988) ≤ 2.88e-7 :=
  dyad_bound (-21.736) 2.88e-7 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem normalized_body {n : ℕ} (height : 1000 ≤ height2 n) :
    (31/250:ℝ)/0.56*foldedFee (comparisonCost (comparisonAddressSize n))*bodyAt n 0.4425 mass32 mass94 ≤ 0.0009 := by
  refine normalized_body_at (by norm_num) (by norm_num) height (by norm_num) (by norm_num) ?_
  unfold anchoredPrice
  rw [show diagonalRate 0.4425 = -0.02875 by norm_num [diagonalRate],
    show positiveRate 0.4425 = -0.04625 by norm_num [positiveRate,gross],
    show inverseRate 0.4425 = -0.0221875 by norm_num [inverseRate,gross]]
  calc
    _ ≤ (31/250:ℝ)/0.56*213*(7200*2.22e-9+11000*3.65e-12+18000000*1.20e-14+12*2.11e-7) := by
      gcongr
      · exact decayD_1000
      · exact decayPL_1000
      · exact decayPH_1000
      · exact decayIL_1000
    _ ≤ _ := by norm_num

theorem normalized_body_988 {n : ℕ} (height : 988 ≤ height2 n) :
    (31/250:ℝ)/0.56*foldedFee (comparisonCost (comparisonAddressSize n))*bodyAt n 0.442 mass32 mass94 ≤ 0.0012 := by
  refine normalized_body_at (by norm_num) (by norm_num) height (by norm_num) (by norm_num) ?_
  unfold anchoredPrice
  rw [show diagonalRate 0.442 = -0.029 by norm_num [diagonalRate],
    show positiveRate 0.442 = -0.046 by norm_num [positiveRate,gross],
    show inverseRate 0.442 = -0.022 by norm_num [inverseRate,gross]]
  calc
    _ ≤ (31/250:ℝ)/0.56*213*(7200*2.38e-9+11000*5.03e-12+18000000*2.14e-14+12*2.88e-7) := by
      gcongr
      · exact decayD_988
      · exact decayPL_988
      · exact decayPH_988
      · exact decayIL_988
    _ ≤ _ := by norm_num

/-- Uniform payment for all actual nonidentity contributions. -/
private theorem folded_on_ray_with {n A B : ℕ} {terminal : ℕ → ℤ} {b cap : ℝ}
    (theta : Theta4) (hn : 2 ≤ n) (ha : n^2 ≤ A) (hab : A ≤ B) (hb : B ≤ n^2+2*n)
    (wide : 2 ≤ B-A) (height : 988 ≤ height2 n) (large : 3 ≤ cutoff n)
    (rad : 0.4949*dyad (height2 n/2) ≤ (halfRadius (B-A):ℝ))
    (volume : 0.56/((31/250:ℝ)*logReference n) ≤ Volume.sieveVolume (cutoff n))
    (splitLower : 0.442 ≤ b) (splitUpper : b ≤ 0.4425) (cap0 : 0 ≤ cap)
    (feeBound : (31/250:ℝ)/0.56*foldedFee (comparisonCost (comparisonAddressSize n))*
        bodyAt n b mass32 mass94 ≤ cap)
    (choices : admissibleTerminal n terminal) (T : Finset Cell)
    (covered : T ⊆ OccupiedSupport.boxesAt n 0 b terminal)
    (chart : Chart n) (columns : Cell → Finset ℕ)
    (witnessed : ∀ k ∈ T, columns k ⊆ witnessedTailColsAt n b terminal k true) :
    (∑ k∈T,|triangularMean (shiftWidth (logReference n)) (fun s =>
      D9SplitFold.tiedContributionOn n A B s b terminal k (chart k s) (columns k))|) ≤
      cap*radiusVolume n A B := by
  let L := logReference n
  let r : ℝ := halfRadius (B-A)
  let fee := foldedFee (comparisonCost (comparisonAddressSize n))
  have Lmin : 684 ≤ L := by
    have hl := mul_le_mul_of_nonneg_right height (log_nonneg (by norm_num : (1:ℝ)≤2))
    rw [height2_log] at hl
    linarith only [hl,Real.log_two_gt_d9]
  have L0 : 0 < L := (by norm_num : (0:ℝ)<684).trans_le Lmin
  have xp : 0 < reference n := by positivity
  have edge : 10 ≤ ((31/250:ℝ)-(gross-b))*L-delta := by
    have slope : 0.016 ≤ (31/250:ℝ)-(gross-b) := by norm_num [gross]; linarith only [splitLower]
    have sub := mul_le_mul_of_nonneg_right slope L0.le
    norm_num [delta] at sub ⊢
    linarith only [Lmin,sub]
  have paid := D9TiedFoldActual.total_on_witnessed_columns theta hn ha hab hb wide
    (le_trans (by norm_num) height) large xp
    (le_trans (by norm_num) splitLower) (splitUpper.trans (by norm_num))
    (by norm_num [gross]; linarith only [splitLower])
    edge choices rad T covered chart columns witnessed
  change (31/250:ℝ)/0.56*fee*bodyAt n b mass32 mass94 ≤ cap at feeBound
  have scale : 0 ≤ r*(0.56/((31/250:ℝ)*L)) := by positivity
  refine paid.trans ?_
  calc
    _ = (r*(0.56/((31/250:ℝ)*L)))*((31/250)/0.56*fee*bodyAt n b mass32 mass94) := by
      change fee*(r/L*bodyAt n b mass32 mass94) = _
      field_simp [L0.ne']
    _ ≤ (r*(0.56/((31/250:ℝ)*L)))*cap := mul_le_mul_of_nonneg_left feeBound scale
    _ ≤ _ := by
      unfold radiusVolume
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left volume (show 0 ≤ r by positivity)) cap0 |>.trans_eq (mul_comm _ _)

theorem folded_on_ray {n A B : ℕ} {terminal : ℕ → ℤ}
    (theta : Theta4) (hn : 2 ≤ n) (ha : n^2 ≤ A) (hab : A ≤ B) (hb : B ≤ n^2+2*n)
    (wide : 2 ≤ B-A) (height : 1000 ≤ height2 n) (large : 3 ≤ cutoff n)
    (rad : 0.4949*dyad (height2 n/2) ≤ (halfRadius (B-A):ℝ))
    (volume : 0.56/((31/250:ℝ)*logReference n) ≤ Volume.sieveVolume (cutoff n))
    (choices : admissibleTerminal n terminal) (T : Finset Cell)
    (covered : T ⊆ OccupiedSupport.boxesAt n 0 0.4425 terminal)
    (chart : Chart n) (columns : Cell → Finset ℕ)
    (witnessed : ∀ k ∈ T, columns k ⊆ witnessedTailColsAt n 0.4425 terminal k true) :
    (∑ k∈T,|triangularMean (shiftWidth (logReference n)) (fun s =>
      D9SplitFold.tiedContributionOn n A B s 0.4425 terminal k (chart k s) (columns k))|) ≤
      0.0009*radiusVolume n A B :=
  folded_on_ray_with theta hn ha hab hb wide (le_trans (by norm_num) height) large rad volume
    (by norm_num) (by norm_num) (by norm_num) (normalized_body height) choices T covered chart columns witnessed

theorem folded_on_ray_988 {n A B : ℕ} {terminal : ℕ → ℤ}
    (theta : Theta4) (hn : 2 ≤ n) (ha : n^2 ≤ A) (hab : A ≤ B) (hb : B ≤ n^2+2*n)
    (wide : 2 ≤ B-A) (height : 988 ≤ height2 n) (large : 3 ≤ cutoff n)
    (rad : 0.4949*dyad (height2 n/2) ≤ (halfRadius (B-A):ℝ))
    (volume : 0.56/((31/250:ℝ)*logReference n) ≤ Volume.sieveVolume (cutoff n))
    (choices : admissibleTerminal n terminal) (T : Finset Cell)
    (covered : T ⊆ OccupiedSupport.boxesAt n 0 0.442 terminal)
    (chart : Chart n) (columns : Cell → Finset ℕ)
    (witnessed : ∀ k ∈ T, columns k ⊆ witnessedTailColsAt n 0.442 terminal k true) :
    (∑ k∈T,|triangularMean (shiftWidth (logReference n)) (fun s =>
      D9SplitFold.tiedContributionOn n A B s 0.442 terminal k (chart k s) (columns k))|) ≤
      0.0012*radiusVolume n A B :=
  folded_on_ray_with theta hn ha hab hb wide height large rad volume
    (by norm_num) (by norm_num) (by norm_num) (normalized_body_988 height) choices T covered chart columns witnessed

#print axioms normalized_body
#print axioms folded_on_ray
#print axioms folded_on_ray_988

end
end OppermannP2.TiedFoldRay1000
