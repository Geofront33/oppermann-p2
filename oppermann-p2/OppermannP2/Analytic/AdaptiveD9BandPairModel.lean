import OppermannP2.Analytic.AdaptiveD9BandPairRounding
import OppermannP2.Analytic.AdaptiveD9BandAnalyticModel
import OppermannP2.Analytic.AdaptiveD9BandPairRoute

/-! A single rounded pair rectangle has a fixed linear combination of the
three D6 decay modes. The rounded density roots are constant in height. -/

namespace OppermannP2.BrunBudget

open Real LegendreP2 AdaptivePairD6Words
open private roomFor from OppermannP2.Analytic.AdaptiveD9BandAnalyticModel

set_option Elab.async false
set_option maxHeartbeats 0

noncomputable section

private def pairModesModel (rho d p n : ℕ) (x y z : ℝ) : ℝ :=
  let R := (upperRoot (rho*unit):ℝ)/unit
  let S := (upperRoot (upperRoot (rho*unit)*unit):ℝ)/unit
  x*(255/100)*((d:ℝ)/100)+y*(66/10)*((p:ℝ)/100)*R+z*(2782/100)*((n:ℝ)/100)*S

private def pairModesSlack (rho d p n : ℕ) : ℝ :=
  let R := (upperRoot (rho*unit):ℝ)/unit
  let S := (upperRoot (upperRoot (rho*unit)*unit):ℝ)/unit
  ((2*(255/100)+1)*((d:ℝ)/100)+1)+
    (((2*(66/10)+1)*((p:ℝ)/100)+1)*R+1)+(((2*(2782/100)+1)*((n:ℝ)/100)+1)*S+1)

private theorem modes_envelope {w : Powers} {x y z : ℝ}
    (dx : WordEnvelope w.diagonal x 2) (dy : WordEnvelope w.positive y 2) (dz : WordEnvelope w.negative z 2)
    (rho d p n : ℕ) :
    WordEnvelope (modes w rho d p n) (pairModesModel rho d p n x y z) (pairModesSlack rho d p n) := by
  have a := (dx.scaled 255 100 (by decide)).scaled d 100 (by decide)
  have b := ((dy.scaled 66 10 (by decide)).scaled p 100 (by decide)).constant_product (upperRoot (rho*unit))
  have c := ((dz.scaled 2782 100 (by decide)).scaled n 100 (by decide)).constant_product
    (upperRoot (upperRoot (rho*unit)*unit))
  exact (a.add b).add c

private theorem scale_hundred (w : ℕ) : scaleWord w 100 100=w := by unfold scaleWord ceilDiv; omega

private theorem right_word_eq (w : Powers) (rho tau : ℕ) :
    BrunD6Budget.word w rho tau=productWord (upperRoot (productWord rho tau*unit)) (modes w rho 100 100 100) := by
  unfold BrunD6Budget.word modes
  rw [scale_hundred,scale_hundred,scale_hundred]

def pairRectangleModel (left : Bool) (p t anchor rho tau : ℕ) (h : ℝ) : ℝ :=
  let d := powerAt (diagonalNumerator p t p anchor*4) 4 h
  let x := powerAt (positiveNumerator p t p anchor) 3 h
  let n := powerAt (negativeNumerator p t p anchor) 5 h
  let O := (upperRoot (productWord rho tau*unit):ℝ)/unit
  if left then pairModesModel rho 77 62 71 d x n*O
  else pairModesModel rho 100 100 100 d x n*O*(77/100)

def pairRectangleSlack (left : Bool) (rho tau : ℕ) : ℝ :=
  let O := (upperRoot (productWord rho tau*unit):ℝ)/unit
  if left then pairModesSlack rho 77 62 71*O+1
  else (pairModesSlack rho 100 100 100*O+1)*(77/100)+1

def PairGridFits (p t anchor : ℕ) : Prop :=
  16*diagonalNumerator p t p anchor ≤ -1280 ∧
    4*positiveNumerator p t p anchor ≤ -1280 ∧ 4*negativeNumerator p t p anchor ≤ -1280

instance (p t anchor : ℕ) : Decidable (PairGridFits p t anchor) := by unfold PairGridFits; infer_instance

theorem PairGridFits.mono {p t a b : ℕ} (fit : PairGridFits p t a) (height : a≤b) : PairGridFits p t b := by
  obtain ⟨d,pw,n⟩ := fit
  unfold PairGridFits
  exact ⟨by unfold diagonalNumerator at d ⊢; omega,
    by unfold positiveNumerator at pw ⊢; omega,by unfold negativeNumerator at n ⊢; omega⟩

private theorem pairGrid_normalized (m : ℤ) (fit : 4*m ≤ -1280) :
    WordEnvelope (Grid.upper (4*m)) ((unit:ℝ)*binaryPower ((m:ℝ)/32)) 2 := by
  have exponent : (((4*m:ℤ):ℝ)/128)=((m:ℝ)/32) := by push_cast; ring
  have envelope := pairGrid_envelope (z:=4*m) fit
  unfold Cutpoints.edge at envelope
  rw [exponent] at envelope
  exact envelope

private theorem pairPowers_envelope {p t anchor : ℕ} (fit : PairGridFits p t anchor) (h : ℕ) :
    let w := powers p t (anchor+h)
    WordEnvelope w.diagonal (powerAt (diagonalNumerator p t p anchor*4) 4 h) 2 ∧
    WordEnvelope w.positive (powerAt (positiveNumerator p t p anchor) 3 h) 2 ∧
    WordEnvelope w.negative (powerAt (negativeNumerator p t p anchor) 5 h) 2 := by
  obtain ⟨df,pf,nf⟩ := fit
  have ds : diagonalNumerator p t p anchor*4-(4*h:ℕ)=diagonalNumerator p t p (anchor+h)*4 := by
    unfold diagonalNumerator; push_cast; ring
  have ps : positiveNumerator p t p anchor-(3*h:ℕ)=positiveNumerator p t p (anchor+h) := by
    unfold positiveNumerator; push_cast; ring
  have ns : negativeNumerator p t p anchor-(5*h:ℕ)=negativeNumerator p t p (anchor+h) := by
    unfold negativeNumerator; push_cast; ring
  change WordEnvelope (Grid.upper (16*diagonalNumerator p t p (anchor+h)))
    (powerAt (diagonalNumerator p t p anchor*4) 4 h) 2 ∧
    WordEnvelope (Grid.upper (4*positiveNumerator p t p (anchor+h)))
      (powerAt (positiveNumerator p t p anchor) 3 h) 2 ∧
    WordEnvelope (Grid.upper (4*negativeNumerator p t p (anchor+h)))
      (powerAt (negativeNumerator p t p anchor) 5 h) 2
  refine ⟨?_,?_,?_⟩
  · let m := diagonalNumerator p t p (anchor+h)
    have exponent : 4*(m*4)=16*m := by ring
    have valid : 4*(m*4) ≤ -1280 := by
      rw [exponent]
      dsimp [m,diagonalNumerator] at df ⊢
      omega
    have d := pairGrid_normalized (m*4) valid
    rw [exponent] at d
    rw [powerAt_shift,ds]
    exact d
  · rw [powerAt_shift,ps]
    exact pairGrid_normalized _ (by unfold positiveNumerator at pf ⊢; omega)
  · rw [powerAt_shift,ns]
    exact pairGrid_normalized _ (by unfold negativeNumerator at nf ⊢; omega)

private theorem pairRectangle_left {p t anchor : ℕ} (fit : PairGridFits p t anchor) (h rho tau : ℕ) :
    WordEnvelope (leftWord p t (anchor+h) rho tau) (pairRectangleModel true p t anchor rho tau h)
      (pairRectangleSlack true rho tau) := by
  obtain ⟨d,pw,n⟩ := pairPowers_envelope (p:=p) (t:=t) (anchor:=anchor) fit h
  exact (modes_envelope (w:=powers p t (anchor+h)) d pw n rho 77 62 71).constant_product
    (upperRoot (productWord rho tau*unit))

private theorem pairRectangle_right {p t anchor : ℕ} (fit : PairGridFits p t anchor) (h rho tau : ℕ) :
    WordEnvelope (rightWord p t (anchor+h) rho tau) (pairRectangleModel false p t anchor rho tau h)
      (pairRectangleSlack false rho tau) := by
  obtain ⟨d,pw,n⟩ := pairPowers_envelope (p:=p) (t:=t) (anchor:=anchor) fit h
  have mode := modes_envelope (w:=powers p t (anchor+h)) d pw n rho 100 100 100
  unfold rightWord
  rw [right_word_eq]
  exact (mode.constant_product (upperRoot (productWord rho tau*unit))).scaled 77 100 (by decide)

theorem pairRectangle_checked (left : Bool) {p t anchor : ℕ} (fit : PairGridFits p t anchor)
    (h rho tau : ℕ) : ∃ w, AdaptivePairSpatialWord.rectangleAt (anchor+h) left p t rho tau=some w ∧
      WordEnvelope w (pairRectangleModel left p t anchor rho tau h) (pairRectangleSlack left rho tau) := by
  obtain ⟨df,pf,nf⟩ := fit
  have legal : PairGridFits p t anchor := ⟨df,pf,nf⟩
  have dr : 4*diagonalNumerator p t p (anchor+h) ≤ 128 := by unfold diagonalNumerator at df ⊢; omega
  have pr : positiveNumerator p t p (anchor+h) ≤ 128 := by unfold positiveNumerator at pf ⊢; omega
  have nr : negativeNumerator p t p (anchor+h) ≤ 128 := by unfold negativeNumerator at nf ⊢; omega
  have read : AdaptivePairSpatialWord.rectangleAt (anchor+h) left p t rho tau=
      some (if left then leftWord p t (anchor+h) rho tau else rightWord p t (anchor+h) rho tau) :=
    ite_eq_left (And.intro dr (And.intro pr nr))
  by_cases axis : left=true
  · subst left
    refine ⟨leftWord p t (anchor+h) rho tau,?_ ,?_⟩
    · simpa only [ite_true] using read
    · exact pairRectangle_left (p:=p) (t:=t) (anchor:=anchor) legal h rho tau
  · have eq : left=false := Bool.eq_false_of_not_eq_true axis
    subst left
    refine ⟨rightWord p t (anchor+h) rho tau,?_ ,?_⟩
    · simpa only [Bool.false_eq_true,ite_false] using read
    · exact pairRectangle_right (p:=p) (t:=t) (anchor:=anchor) legal h rho tau

private theorem pairModes_convex (p t anchor rho d pos neg : ℕ) {A B : ℝ}
    (ap : 0 ≤ A) (bp : 0 ≤ B) (room : 2*B ≤ (3*log 2/32)*A) :
    ConvexOn ℝ (Set.Ici 0) (fun h => (A+B*h)*pairModesModel rho d pos neg
      (powerAt (diagonalNumerator p t p anchor*4) 4 h) (powerAt (positiveNumerator p t p anchor) 3 h)
      (powerAt (negativeNumerator p t p anchor) 5 h)) := by
  let R := (upperRoot (rho*unit):ℝ)/unit
  let S := (upperRoot (upperRoot (rho*unit)*unit):ℝ)/unit
  let x := (255/100:ℝ)*((d:ℝ)/100)
  let y := (66/10:ℝ)*((pos:ℝ)/100)*R
  let z := (2782/100:ℝ)*((neg:ℝ)/100)*S
  have cd := convex_weighted_powerAt (diagonalNumerator p t p anchor*4) 4 bp (by decide)
    (c:=x) (by unfold x; positivity) (roomFor ap room (by decide))
  have cp := convex_weighted_powerAt (positiveNumerator p t p anchor) 3 bp (by decide)
    (c:=y) (by unfold y R; positivity) room
  have cn := convex_weighted_powerAt (negativeNumerator p t p anchor) 5 bp (by decide)
    (c:=z) (by unfold z S; positivity) (roomFor ap room (by decide))
  apply ((cd.add cp).add cn).congr
  intro _ _
  simp only [pairModesModel,Pi.add_apply,x,y,z,R,S]
  ring

theorem pairRectangle_convex (left : Bool) (p t anchor rho tau : ℕ) {A B : ℝ}
    (ap : 0 ≤ A) (bp : 0 ≤ B) (room : 2*B ≤ (3*log 2/32)*A) :
    ConvexOn ℝ (Set.Ici 0) (fun h => (A+B*h)*pairRectangleModel left p t anchor rho tau h) := by
  let O := (upperRoot (productWord rho tau*unit):ℝ)/unit
  cases left
  · have raw := (pairModes_convex p t anchor rho 100 100 100 ap bp room).smul
      (c:=O*(77/100)) (by unfold O; positivity)
    apply raw.congr
    intro _ _
    simp only [pairRectangleModel,Bool.false_eq_true,ite_false,O,smul_eq_mul]
    ring
  · have raw := (pairModes_convex p t anchor rho 77 62 71 ap bp room).smul (c:=O) (by unfold O; positivity)
    apply raw.congr
    intro _ _
    simp only [pairRectangleModel,ite_true,O,smul_eq_mul]
    ring

#print axioms pairRectangle_left
#print axioms pairRectangle_right
#print axioms pairRectangle_checked
#print axioms pairRectangle_convex

end
end OppermannP2.BrunBudget
