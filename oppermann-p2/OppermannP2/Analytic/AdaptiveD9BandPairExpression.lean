import OppermannP2.Analytic.AdaptiveD9BandPairModel
import OppermannP2.Analytic.AdaptiveD9BandPairGridTape

/-! One fixed pair route gives an integer price, its convex model, and a
bound on the accumulated upward rounding. -/

namespace OppermannP2.AdaptivePairSpatialWord

open BrunBudget Real

set_option Elab.async false
set_option maxHeartbeats 0

inductive PairExpression where
  | zero
  | rectangle (left : Bool) (p t rho tau : ℕ)
  | add (first rest : PairExpression)
  | scale (numerator denominator : ℕ) (expr : PairExpression)

def PairExpression.eval (a : ℕ) : PairExpression → Option ℕ
  | .zero => some 0
  | .rectangle left p t rho tau => rectangleAt a left p t rho tau
  | .add first rest => do
    let x ← first.eval a
    let y ← rest.eval a
    some (x+y)
  | .scale c d expr => (expr.eval a).map (fun w => scaleWord w c d)

def PairExpression.fastEval (a : ℕ) : PairExpression → Option ℕ
  | .zero => some 0
  | .rectangle left p t rho tau => fastRectangleAt a left p t rho tau
  | .add first rest => do
    let x ← first.fastEval a
    let y ← rest.fastEval a
    some (x+y)
  | .scale c d expr => (expr.fastEval a).map (fun w => scaleWord w c d)

theorem PairExpression.fastEval_eq (expr : PairExpression) (a : ℕ) : expr.fastEval a=expr.eval a := by
  induction expr with
  | zero => rfl
  | rectangle left p t rho tau => exact fastRectangleAt_eq a left p t rho tau
  | add first rest left right => simp only [fastEval,eval,left,right]
  | scale c d expr equality => simp only [fastEval,eval,equality]

noncomputable def PairExpression.model (anchor : ℕ) (h : ℝ) : PairExpression→ℝ
  | .zero => 0
  | .rectangle left p t rho tau => pairRectangleModel left p t anchor rho tau h
  | .add first rest => first.model anchor h+rest.model anchor h
  | .scale c d expr => expr.model anchor h*((c:ℝ)/d)

noncomputable def PairExpression.slack : PairExpression→ℝ
  | .zero => 0
  | .rectangle left _ _ rho tau => pairRectangleSlack left rho tau
  | .add first rest => first.slack+rest.slack
  | .scale c d expr => expr.slack*((c:ℝ)/d)+1

def PairExpression.Fits (anchor : ℕ) : PairExpression→Prop
  | .zero => True
  | .rectangle _ p t _ _ => PairGridFits p t anchor
  | .add first rest => first.Fits anchor ∧ rest.Fits anchor
  | .scale _ d expr => 0<d ∧ expr.Fits anchor

def PairExpression.fitsCheck (anchor : ℕ) : PairExpression→Bool
  | .zero => true
  | .rectangle _ p t _ _ => decide (PairGridFits p t anchor)
  | .add first rest => first.fitsCheck anchor && rest.fitsCheck anchor
  | .scale _ d expr => Nat.ble 1 d && expr.fitsCheck anchor

theorem PairExpression.fitsCheck_sound {anchor : ℕ} {expr : PairExpression} (check : expr.fitsCheck anchor=true) :
    expr.Fits anchor := by
  induction expr with
  | zero => trivial
  | rectangle left p t rho tau =>
    change PairGridFits p t anchor
    exact of_decide_eq_true check
  | add first rest left right =>
    obtain ⟨yes,more⟩ := Bool.and_eq_true_iff.mp check
    exact ⟨left yes,right more⟩
  | scale c d expr recurse =>
    obtain ⟨positive,rest⟩ := Bool.and_eq_true_iff.mp check
    exact ⟨Nat.le_of_ble_eq_true positive,recurse rest⟩

instance fitsDecidable (anchor : ℕ) : (expr : PairExpression) → Decidable (expr.Fits anchor)
  | .zero => isTrue trivial
  | .rectangle _ p t _ _ => inferInstanceAs (Decidable (PairGridFits p t anchor))
  | .add first rest =>
    letI := fitsDecidable anchor first
    letI := fitsDecidable anchor rest
    inferInstanceAs (Decidable (first.Fits anchor ∧ rest.Fits anchor))
  | .scale _ d expr =>
    letI := fitsDecidable anchor expr
    inferInstanceAs (Decidable (0<d ∧ expr.Fits anchor))

theorem PairExpression.Fits.mono {a b : ℕ} {expr : PairExpression} (fit : expr.Fits a) (height : a≤b) :
    expr.Fits b := by
  induction expr with
  | zero => trivial
  | rectangle left p t rho tau => exact PairGridFits.mono fit height
  | add first rest left right => exact ⟨left fit.1,right fit.2⟩
  | scale c d expr recurse => exact ⟨fit.1,recurse fit.2⟩

theorem PairExpression.envelope (anchor h : ℕ) (expr : PairExpression) (fit : expr.Fits anchor) :
    ∃ w, expr.eval (anchor+h)=some w ∧ WordEnvelope w (expr.model anchor h) expr.slack := by
  induction expr with
  | zero => exact ⟨0,rfl,⟨by simp [model],by simp [model],by simp [model,slack]⟩⟩
  | rectangle left p t rho tau => exact pairRectangle_checked left fit h rho tau
  | add first rest left right =>
    obtain ⟨x,hx,px⟩ := left fit.1
    obtain ⟨y,hy,py⟩ := right fit.2
    exact ⟨x+y,by simp [eval,hx,hy],px.add py⟩
  | scale c d expr recurse =>
    obtain ⟨w,read,estimate⟩ := recurse fit.2
    exact ⟨scaleWord w c d,by simp [eval,read],estimate.scaled c d fit.1⟩

theorem PairExpression.convex (anchor : ℕ) (expr : PairExpression) {A B : ℝ}
    (ap : 0≤A) (bp : 0≤B) (room : 2*B≤(3*log 2/32)*A) :
    ConvexOn ℝ (Set.Ici 0) (fun h => (A+B*h)*expr.model anchor h) := by
  induction expr with
  | zero => simpa only [model,mul_zero] using convexOn_const (0:ℝ) (convex_Ici (0:ℝ))
  | rectangle left p t rho tau => exact pairRectangle_convex left p t anchor rho tau ap bp room
  | add first rest left right =>
    simpa only [model,mul_add,Pi.add_def] using left.add right
  | scale c d expr recurse =>
    have nonnegative : 0≤(c:ℝ)/d := by positivity
    apply (recurse.smul nonnegative).congr
    intro _ _
    simp only [model,smul_eq_mul]
    ring

def prefixExpression (p t rho tau : ℕ) (left : Bool) : PairExpression :=
  if left then .scale 867 1000 (.rectangle true p t rho tau)
  else .rectangle false t p tau rho

def twoBitsExpression (p t rho tau : ℕ) (route : TailChoice) : PairExpression :=
  let half := ceilDiv tau 2
  let orient := fun left j w =>
    if left then PairExpression.rectangle true p j rho w else .rectangle false j p w rho
  match route with
  | .separate low high => .add (orient low t tau) (orient high (t+1) half)
  | .bothLeft => .scale (72*867) 100000 (.add (orient true t tau) (orient true (t+1) half))
  | .bothRight => .scale 72 100 (.add (orient false t tau) (orient false (t+1) half))

private def tailExpression (p q level : ℕ) (support : ℕ→ℕ) (route : ℕ→TailChoice) : List ℕ→PairExpression
  | [] => .zero
  | k::ks =>
    let rest := tailExpression p q level support route ks
    let density := support k
    if density=0 then rest else .add
      (twoBitsExpression p (q+level/4-k) (AdaptivePairD6Words.primeWord p)
        (productWord (AdaptivePairD6Words.primeWord q) density) (route k)) rest

def spatialExpression (Z p q level : ℕ) (support : ℕ→ℕ) (route : PairChoice) : PairExpression :=
  .scale (fractionWord (62*Z) 100) unit (.add
    (.scale 7 2 (prefixExpression p (q+level/4-15) (AdaptivePairD6Words.primeWord p)
      (AdaptivePairD6Words.primeWord q) route.prefixLeft))
    (tailExpression p q level support route.tail (List.Ico 1 16)))

private theorem prefixExpression_eval (a p t rho tau : ℕ) (left : Bool) :
    (prefixExpression p t rho tau left).eval a=prefixWith a p t rho tau left := by
  cases left <;> rfl

private theorem twoBitsExpression_eval (a p t rho tau : ℕ) (route : TailChoice) :
    (twoBitsExpression p t rho tau route).eval a=twoBitsWith a p t rho tau route := by
  cases route with
  | separate lo hi => cases lo <;> cases hi <;> rfl
  | bothLeft =>
    simp only [twoBitsExpression,ite_true,PairExpression.eval,twoBitsWith]
    cases rectangleAt a true p t rho tau <;>
      cases rectangleAt a true p (t+1) rho (ceilDiv tau 2) <;> rfl
  | bothRight =>
    simp only [twoBitsExpression,Bool.false_eq_true,ite_false,PairExpression.eval,twoBitsWith]
    cases rectangleAt a false t p tau rho <;>
      cases rectangleAt a false (t+1) p (ceilDiv tau 2) rho <;> rfl

private theorem tailExpression_eval (a p q level : ℕ) (support : ℕ→ℕ) (route : ℕ→TailChoice) (cells : List ℕ) :
    (tailExpression p q level support route cells).eval a=tailWith a p q level support route cells := by
  induction cells with
  | nil => rfl
  | cons k ks ih =>
    unfold tailExpression tailWith
    by_cases empty : support k=0
    · simp only [empty,ite_true,ih]
      cases tailWith a p q level support route ks <;> rfl
    · simp only [empty,ite_false,PairExpression.eval,ih,twoBitsExpression_eval]
      cases tailWith a p q level support route ks <;>
        cases twoBitsWith a p (q+level/4-k) (AdaptivePairD6Words.primeWord p)
          (productWord (AdaptivePairD6Words.primeWord q) (support k)) (route k) <;> rfl

theorem spatialExpression_eval (Z a p q level : ℕ) (support : ℕ→ℕ) (route : PairChoice) :
    (spatialExpression Z p q level support route).eval a=spatialWith Z a p q level support route := by
  have commutative (c w : ℕ) : scaleWord w c unit=productWord c w := by
    unfold scaleWord productWord
    rw [Nat.mul_comm]
  simp only [spatialExpression,PairExpression.eval,prefixExpression_eval,tailExpression_eval,spatialWith]
  cases prefixWith a p (q+level/4-15) (AdaptivePairD6Words.primeWord p)
    (AdaptivePairD6Words.primeWord q) route.prefixLeft <;>
  cases tailWith a p q level support route.tail (List.Ico 1 16) <;> simp [commutative]

#print axioms PairExpression.envelope
#print axioms PairExpression.fastEval_eq
#print axioms PairExpression.convex
#print axioms spatialExpression_eval

end OppermannP2.AdaptivePairSpatialWord
