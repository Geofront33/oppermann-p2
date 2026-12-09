import NearProfileWords988
import CompactDiagonalArea1077

/-! This certificate uses only the six fixed deficit shells and fifteen
fixed area fractions. Each row checks a common rational expression in the
same certified smooth profiles. -/

namespace OppermannP2.NearScalarQuote988

open Finset Real
open NearProfileWords988
open CompactDiagonalArea1077 (rootUpper root_upper)
open SmoothProfileRecurrence (last scale)

noncomputable section

def shellEnds : Array ℕ := #[0,1,2,4,7,11,16]

def leadingEnds : Array ℚ := #[0,0.043,0.05,0.055,0.06,0.07,0.082,0.1,0.124]

def axisFloor (s : ℕ) : ℚ := 0.442-(shellEnds[s+1]! : ℚ)/988

def areaEnd (i : ℕ) : ℚ := 0.55-0.004*(i : ℚ)

def smoothCap (i : ℕ) : ℚ :=
  max 0.044 (min 0.124 (1.000456*(areaEnd i+2/988)-0.442))

def quotientLeft (s : ℕ) : ℚ := axisFloor s-0.4

def quotientRight : ℚ := 0.442+1/988-0.124

def quotientStep (s : ℕ) : ℚ := (quotientRight-quotientLeft s)/12

def quotientEnd (s j : ℕ) : ℚ := quotientLeft s+(j : ℚ)*quotientStep s

def anchorLog : ℚ := 988*0.6931471803

def markFloor (s j : ℕ) : ℚ := max 0.124 (axisFloor s-quotientEnd s (j+1))

def primeMass (a b : ℚ) : ℚ :=
  let x := (b-a)/a
  let t := a*anchorLog
  x-x^2/2+x^3/3+151.3/(4*t^4)+181.56/t^5+1/(2 : ℚ)^42

def harmonicMass (s : ℕ) (a t : ℚ) : ℚ :=
  (harmonicWords[min ⌊32*a/t⌋₊ last]! : ℚ)/scale*(0.433*quotientStep s*anchorLog)

def plainQuote (s i : ℕ) : ℚ :=
  (0.896 : ℚ)^2*(squareWords[min ⌊32*axisFloor s/smoothCap i⌋₊ last]! : ℚ)/scale

def leadQuote (s i j l : ℕ) : ℚ :=
  let a := leadingEnds[l]!
  let z := quotientEnd s j
  let upper := min (smoothCap i) (min leadingEnds[l+1]! (quotientEnd s (j+1)))
  let direct := harmonicMass s z (max 0.044 upper)
  if upper < a then 0 else
    if a = 0 then direct else
    let t := max 0.044 (min upper ((0.55-markFloor s j-2*a)/3))
    min direct (primeMass a upper*harmonicMass s (max 0 (z-upper)) t)

def markedSlot (s i j : ℕ) : ℚ :=
  let c := markFloor s j
  2.004*(1-(263/125 : ℚ)*c)^2/(c*anchorLog)*
    min (harmonicMass s (quotientEnd s j) (smoothCap i))
      (∑ l ∈ range 8,leadQuote s i j l)

def markedQuote (s i : ℕ) : ℚ := ∑ j ∈ range 12,markedSlot s i j

def collision (s i : ℕ) : ℚ :=
  let L : ℚ := 988*0.6931471808
  3.8+0.481*min ((areaEnd i-axisFloor s)*L) (2.81+max 0 (areaEnd i-0.5)*L)

def clip (i : ℕ) : ℚ := if i=14 then 0.019745 else 1

def rawQuote (s i : ℕ) : ℚ :=
  rootUpper 2*(rootUpper (plainQuote s i)+rootUpper (markedQuote s i))*
    rootUpper (collision s i)*clip i

private def quoteWords : Array ℕ := #[
  23863936847, 21890117115, 20106903278, 18197139930, 16308551339,
  14556985495, 12981700862, 11450818060, 9966336259, 8639233514,
  7404045535, 6227772849, 5158339817, 4406102805, 78721794,
  24042222192, 22049931491, 20262507575, 18336808062, 16449933366,
  14757280010, 13085793441, 11605771934, 10121023144, 8716109216,
  7474633481, 6305900409, 5180750150, 4454591958, 79479360,
  24427881729, 22565058504, 20631418667, 18764300702, 16835579407,
  14991370208, 13358828659, 11832446762, 10298366412, 8904471058,
  7627741647, 6428134410, 5319037313, 4560026968, 81494760,
  25237173144, 23305405585, 21309074693, 19386367253, 17357991406,
  15484270753, 13766376804, 12150534586, 10627952367, 9180609096,
  7844850821, 6605125779, 5469621865, 4685258167, 84680448,
  26253457345, 24243102127, 22299177306, 20154942346, 18090851499,
  16144852894, 14332417060, 12639826387, 11043442579, 9565852381,
  8198448546, 6873586967, 5698164309, 4906442440, 88661964,
  27699875752, 25388920780, 23341770403, 21213724529, 19032312001,
  16957221973, 15024221400, 13226180102, 11556528434, 10027178179,
  8563906621, 7223441335, 5982455439, 5157339452, 93240248]

def quote (s i : ℕ) : ℚ := (quoteWords[15*s+i]! : ℚ)/10000000000

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem quote_certificate (s : Fin 6) (i : Fin 15) :
    rawQuote s i ≤ quote s i := by
  fin_cases s <;> fin_cases i <;> decide +kernel

private theorem quote_step (s : Fin 6) (i : Fin 14) : quote s ((i : ℕ)+1) ≤ quote s i := by
  fin_cases s <;> fin_cases i <;> decide +kernel

theorem quote_nonneg (s i : ℕ) : 0 ≤ (quote s i : ℝ) := by
  unfold quote
  push_cast
  positivity

theorem quote_antitone (s : Fin 6) : AntitoneOn (fun i => (quote s i : ℝ)) (Set.Iio 15) := by
  intro i hi j hj ij
  change j < 15 at hj
  induction j, ij using Nat.le_induction with
  | base => exact le_rfl
  | succ j ij ih =>
    have h := quote_step s ⟨j, by omega⟩
    exact (show (quote s (j+1) : ℝ) ≤ quote s j by exact_mod_cast h).trans (ih (by omega))

def shellWeight (s : ℕ) : ℚ := ∑ k ∈ Ico shellEnds[s]! shellEnds[s+1]!, (0.707107 : ℚ)^k

def shellSum : ℚ :=
  ∑ s ∈ range 6, shellWeight s*(3.952*(∑ i ∈ range 15,quote s i)+quote s 0)

set_option maxRecDepth 8192 in
theorem shell_sum_le : shellSum ≤ 25910560/100000 := by
  decide +kernel

#print axioms quote_certificate
#print axioms shell_sum_le

end
end OppermannP2.NearScalarQuote988
