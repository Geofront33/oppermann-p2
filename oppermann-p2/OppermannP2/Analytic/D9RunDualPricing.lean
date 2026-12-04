import OppermannP2.Analytic.D9RunPricingHeight
import OppermannP2.Analytic.D9RunDualWords

/-! Apply the amortized fast share to a whole run, using the original
certificate for its anchored price and the same modulus-bit geometry. -/

namespace OppermannP2.D9CoarseProfile

open Finset Real BrunBudget
open private D9TerminalFirst.swap from OppermannP2.Analytic.D9TerminalSpatial1837

noncomputable def runSlow (L H : ℕ) : ℝ := binaryPower (-3*(H-L:ℕ)/8)
noncomputable def runFast (L H : ℕ) : ℝ := binaryPower (-5*(H-L:ℕ)/8)

private theorem runSlow_eq {L H : ℕ} (later : L ≤ H) : runSlow L H = heightDecay (4*L) (4*H) := by
  unfold runSlow heightDecay
  congr 1
  rw [Nat.cast_sub later]
  push_cast
  ring

private theorem value_nonnegative (w : ℕ) : 0 ≤ value w := by unfold value; positivity

private theorem le_of_value_le {a b : ℕ} (h : value a ≤ value b) : a ≤ b := by
  unfold value at h
  exact_mod_cast (div_le_div_iff_of_pos_right (show (0:ℝ)<unit by positivity)).mp h

/-- The original relative geometry applied at the current height, before
rounding or comparing the endpoint price. -/
private theorem d6_run_sum_price {n A P T a count : ℕ} (hn : 1999 ≤ n) (hA : A=n^2 ∨ A=n*(n+1))
    (score : (2:ℕ)^a ≤ (n^2+2*n)^4)
    (p t : ℕ→ℕ) (geometry : ∀ k<count, p k ≤ P ∧ t k ≤ T ∧ k+p k+t k ≤ P+T)
    (M B : ℕ→Finset ℕ) (w c : ℕ→ℝ)
    (mbox : ∀ k<count, M k⊆Ico (2^(t k)) (2*2^(t k)))
    (bbox : ∀ k<count, B k⊆Ico (2^(p k)) (2*2^(p k)))
    (mw : ∀ k<count, ∀ m∈M k, |w m| ≤ 1) (bc : ∀ k<count, ∀ d∈B k, |c d| ≤ 1)
    {rho tau : ℕ} (mcount : ∀ k<count, ((M k).card:ℝ) ≤ value tau*((2^(t k):ℕ):ℝ))
    (bcount : ∀ k<count, ((B k).card:ℝ) ≤ value rho*((2^(p k):ℕ):ℝ)) :
    (∑ k∈range count, |halfTentRectangle n A (M k) (B k) w c|/sqrt ((n:ℝ)^2+2*n)) ≤ 
      BrunD6Budget.price P T a (value rho) (value tau)*((1-(177/250:ℝ)^count)/(1-177/250)) := by
  have rhoPos := value_nonnegative rho
  have tauPos := value_nonnegative tau
  have fee (k : ℕ) (hk : k < count) :
      |halfTentRectangle n A (M k) (B k) w c|/sqrt ((n:ℝ)^2+2*n) ≤ 
        BrunD6Budget.price P T a (value rho) (value tau)*(177/250:ℝ)^k+0 := by
    obtain ⟨pMono,tMono,room⟩ := geometry k hk
    have bound := BrunD6Budget.normalized hn hA score (M k) (B k) w c (mbox k hk) (bbox k hk)
      (mw k hk) (bc k hk) rhoPos tauPos (mcount k hk) (bcount k hk)
    have part := d6_run_le_endpoint (a:=a) rhoPos pMono tMono room
    apply bound.trans
    unfold BrunD6Budget.price
    exact (mul_le_mul_of_nonneg_left part (sqrt_nonneg _)).trans_eq (by ring)
  simpa only [mul_zero,add_zero] using run_sum_le (by norm_num : (177/250:ℝ)≠1) fee

open BrunLag BrunRectangle in
private theorem d7_cell_to_endpoint {n A p t j P T J a distance : ℕ} (hn : 1999 ≤ n)
    (hA : A=n^2 ∨ A=n*(n+1)) (shortAxis : j ≤ p) (score : (2:ℕ)^a ≤ (n^2+2*n)^4)
    (M B : Finset ℕ) (w c : ℕ→ℝ)
    (mbox : M⊆Ico (2^t) (2*2^t)) (bbox : B⊆Ico (2^p) (2*2^p))
    (mw : ∀ m∈M, |w m| ≤ 1) (bc : ∀ d∈B, |c d| ≤ 1)
    {ρ τ α β L : ℝ} (hρ : 0 ≤ ρ) (hτ : 0 ≤ τ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (mcount : (M.card:ℝ) ≤ τ*((2^t:ℕ):ℝ)) (bcount : (B.card:ℝ) ≤ ρ*((2^p:ℕ):ℝ))
    (hpos : ∀ u∈B, ∑ d∈forwardLags B (2^j) u, positiveWeight ((2^j:ℕ):ℝ) d
 ≤ α*((2^j:ℕ):ℝ))
    (hneg : ∀ u∈B, ∑ d∈forwardLags B (2^j) u, negativeWeight ((2^j:ℕ):ℝ) d
 ≤ β*sqrt ((2^j:ℕ):ℝ))
    (pMono : p ≤ P) (tMono : t ≤ T) (jMono : j ≤ J) (shift : J+p ≤ j+P)
    (room : distance+p+t ≤ P+T) (length : lengthFactor p j ≤ L) :
    |halfTentRectangle n A M B w c|/sqrt ((n:ℝ)^2+2*n) ≤ 
      (sqrt (ρ*τ)*lengthFactor P J*
        sqrt (diagonalPart P T J a^2+positivePart P T J a α^2+negativePart P T J a β^2)) *
          (L/lengthFactor P J)*(177/250:ℝ)^distance := by
  refine (halfTent_D7_quarter_score hn hA shortAxis score M B w c mbox bbox mw bc hρ hτ hα hβ
    mcount bcount hpos hneg).trans ?_
  have len : 0 < lengthFactor P J := sqrt_pos.mpr (add_pos zero_lt_one (binaryPower_pos _))
  refine (mul_le_mul_of_nonneg_left
    (d7_run_le_endpoint pMono tMono jMono shift room length) (sqrt_nonneg _)).trans_eq ?_
  field_simp [len.ne']
  <;> ring

open BrunLag BrunRectangle in
theorem Method.run_sound_dual {n A i last L H count : ℕ} (method : Method)
    (valid : method.valid i last (4*L)) (fitted : method.shiftFits last count)
    (hn : 1999 ≤ n) (hA : A=n^2 ∨ A=n*(n+1)) (later : L ≤ H) (height : (2:ℕ)^(4*H) ≤ (n^2+2*n)^4)
    (fits : count ≤ last+1) (positive : 0<count)
    (P : Finset ℕ) (D : ℕ→Finset ℕ) (w c : ℕ→ℝ)
    (pBox : P⊆Ico (2^i) (2*2^i)) (dBox : ∀ k<count, D k⊆Ico (2^(last-k)) (2*2^(last-k)))
    (prime : ∀ p∈P,p.Prime) (pWeight : ∀ p∈P, |w p| ≤ 1) (dWeight : ∀ k<count, ∀ d∈D k, |c d| ≤ 1)
    {rho tau : ℕ} (pCount : (P.card:ℝ) ≤ value rho*(2:ℝ)^i)
    (dCount : ∀ k<count, ((D k).card:ℝ) ≤ value tau*(2:ℝ)^(last-k))
    {quote debit : ℕ} {roots : RootBounds} (word : method.wordCheck tau rho quote roots)
    (run : method.debitCheck last count quote debit) :
    method.runFastWord roots ≤ debit ∧
      (∑ k∈range count, |halfTentRectangle n A (D k) P c w|/sqrt ((n:ℝ)^2+2*n)) ≤ 
        runSlow L H*(value debit-value (method.runFastWord roots))+runFast L H*value (method.runFastWord roots) := by
  let loss := ∑ k∈range count, |halfTentRectangle n A (D k) P c w|/sqrt ((n:ℝ)^2+2*n)
  let slow := runSlow L H
  let fast := runFast L H
  let paid := method.runFactor last count
  have sn : 0 ≤ slow := (binaryPower_pos _).le
  have fn : fast ≤ slow := (height_component_factors (show (0:ℝ) ≤ (H-L:ℕ) by positivity)).1
  have factorOne := method.one_le_runFactor positive fitted
  have factor : 0 ≤ paid := zero_le_one.trans factorOne
  have finish {mass share price : ℝ}
      (geometry : loss ≤ price*paid) (heightBound : price ≤ slow*(mass-share)+fast*share)
      (fastWord : value (method.runFastWord roots) ≤ share) (shareBound : share ≤ mass)
      (quoted : mass ≤ value quote) :
      method.runFastWord roots ≤ debit ∧ loss ≤ 
        slow*(value debit-value (method.runFastWord roots))+fast*value (method.runFastWord roots) := by
    have q := quote_dual_run sn fn factorOne (value_nonnegative _) fastWord shareBound quoted
      (Method.debitCheck_sound positive fitted run)
    exact ⟨le_of_value_le q.1, geometry.trans ((mul_le_mul_of_nonneg_right heightBound factor).trans q.2)⟩
  have common : loss ≤ slow*value debit := by
    have hs := method.run_sound_height valid fitted hn hA later height fits P D w c pBox dBox prime pWeight dWeight
      pCount dCount
    rw [←runSlow_eq later] at hs
    exact hs.trans (mul_le_mul_of_nonneg_left (Method.run_quote_sound positive fitted word run) sn)
  have pNat : (P.card:ℝ) ≤ value rho*((2^i:ℕ):ℝ) := by push_cast; exact pCount
  have dNat (k : ℕ) (hk : k<count) : ((D k).card:ℝ) ≤ value tau*((2^(last-k):ℕ):ℝ) := by
    push_cast
    exact dCount k hk
  have room (k : ℕ) (hk : k<count) : k+(last-k)+i ≤ last+i := by omega
  have swapped : loss=∑ k∈range count, |halfTentRectangle n A P (D k) w c|/sqrt ((n:ℝ)^2+2*n) := by
    apply sum_congr rfl
    intro k _
    rw [D9TerminalFirst.swap n A]
  have rhoPos := value_nonnegative rho
  have tauPos := value_nonnegative tau
  cases method with
  | early | direct => simpa [Method.runFastWord,value] using And.intro (Nat.zero_le debit) common
  | d6 onPrime powers =>
    cases onPrime with
    | false =>
      have geometry := d6_run_sum_price (P:=last) (T:=i) hn hA height (fun k => last-k) (fun _ => i)
        (fun k hk => ⟨Nat.sub_le _ _,le_rfl,room k hk⟩) (fun _ => P) D w c (fun _ _ => pBox) dBox
        (fun _ _ => pWeight) dWeight (fun _ _ => pNat) dNat
      rw [←swapped] at geometry
      exact finish geometry (d6Price_le_dual later valid word) (d6FastWord_le_share powers roots)
        (d6Share_le_mass powers roots) (d6Mass_le_word word)
    | true =>
      have geometry := d6_run_sum_price (P:=i) (T:=last) hn hA height (fun _ => i) (fun k => last-k)
        (fun k hk => ⟨le_rfl,Nat.sub_le _ _,by have := room k hk; omega⟩) D (fun _ => P) c w dBox (fun _ _ => pBox)
        dWeight (fun _ _ => pWeight) dNat (fun _ _ => pNat)
      exact finish geometry (d6Price_le_dual later valid word) (d6FastWord_le_share powers roots)
        (d6Share_le_mass powers roots) (d6Mass_le_word word)
  | ordinary shift powers =>
    let price := sqrt (value tau*value rho)*lengthFactor last shift*
      sqrt (diagonalPart last i shift (4*H)^2+positivePart last i shift (4*H) (4/15)^2+
        negativePart last i shift (4*H) (4/3)^2)
    let ratio := lengthFactor (last+1-count) shift/lengthFactor last shift
    have fee (k : ℕ) (hk : k<count) :
        |halfTentRectangle n A P (D k) w c|/sqrt ((n:ℝ)^2+2*n) ≤ 
          (price*ratio)*(177/250:ℝ)^k+0 := by
      have jFits : shift ≤ last-k := by change shift ≤ last+1-count at fitted; omega
      have L : lengthFactor (last-k) shift ≤ lengthFactor (last+1-count) shift :=
        lengthFactor_le_run_start (by omega)
      rw [add_zero]
      exact d7_cell_to_endpoint hn hA jFits height P (D k) w c pBox (dBox k hk) pWeight (dWeight k hk)
        tauPos rhoPos (by norm_num) (by norm_num) pNat (dNat k hk)
        (fun _ _ => (ordinary_lag_budgets (by positivity : 0<(2:ℕ)^shift)).1)
        (fun _ _ => (ordinary_lag_budgets (by positivity : 0<(2:ℕ)^shift)).2)
        (Nat.sub_le _ _) le_rfl le_rfl (Nat.add_le_add_left (Nat.sub_le _ _) _)
        (room k hk) L
    have geometry := run_sum_le (by norm_num : (177/250:ℝ)≠1) fee
    rw [←swapped, mul_zero,add_zero,mul_assoc] at geometry
    exact finish geometry (d7Price_le_dual later ordinary_lag_words.1 ordinary_lag_words.2 valid.2 word)
      (d7FastWord_le_share powers roots) (d7Share_le_mass word) (d7Mass_le_word word)
  | prime shift powers lag =>
    obtain ⟨pLarge,sPos,sFits,sCap,endpoint,lagPower⟩ := valid
    let α : ℝ := originalPositive shift
    let β : ℝ := min (4/3) ((2:ℝ)^(-(shift:ℝ)/8)+1600/(207*(shift:ℝ)))
    let price := sqrt (value rho*value tau)*lengthFactor i shift*
      sqrt (diagonalPart i last shift (4*H)^2+positivePart i last shift (4*H) α^2+
        negativePart i last shift (4*H) β^2)
    have αPos : 0 ≤ α := by
      unfold α originalPositive
      push_cast
      exact le_min (by norm_num) (mul_nonneg (by norm_num) (le_min (by norm_num) (by positivity)))
    have βPos : 0 ≤ β := le_min (by norm_num) (by positivity)
    have len : 0<lengthFactor i shift := sqrt_pos.mpr (add_pos zero_lt_one (binaryPower_pos _))
    have fee (k : ℕ) (hk : k<count) :
        |halfTentRectangle n A (D k) P c w|/sqrt ((n:ℝ)^2+2*n) ≤ 
          price*(177/250:ℝ)^k+0 := by
      have quoted := d7_cell_to_endpoint hn hA sFits height (D k) P c w (dBox k hk) pBox
        (dWeight k hk) pWeight rhoPos tauPos αPos βPos (dNat k hk) pNat
        (fun _ hu => (prime_lag_budgets pLarge sPos sFits sCap pBox prime hu).1)
        (fun _ hu => (prime_lag_budgets pLarge sPos sFits sCap pBox prime hu).2)
        le_rfl (Nat.sub_le _ _) le_rfl le_rfl
        (by have := room k hk; omega : k+i+(last-k) ≤ i+last) (le_refl (lengthFactor i shift))
      rw [div_self len.ne',mul_one] at quoted
      exact quoted.trans_eq (by ring)
    have geometry := run_sum_le (by norm_num : (177/250:ℝ)≠1) fee
    rw [mul_zero,add_zero] at geometry
    exact finish geometry (d7Price_le_dual later (primePositiveWord_sound sPos)
      (primeNegativeWord_sound sPos lagPower) endpoint word) (d7FastWord_le_share powers roots)
      (d7Share_le_mass word) (d7Mass_le_word word)

#print axioms Method.run_sound_dual

end OppermannP2.D9CoarseProfile
