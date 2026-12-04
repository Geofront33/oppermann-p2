import OppermannP2.Analytic.D9GeometricRun
import OppermannP2.Analytic.BrunHeightDecay

/-! Height and modulus-bit decay can be applied to the same original D7
word. The angle and lag bounds are independent of the height. -/

namespace OppermannP2.D9CoarseProfile

open Real BrunBudget

open Finset in
theorem d6_run_sum_height {n A P T a₀ a count : ℕ} (hn : 1999 ≤ n) (hA : A=n^2 ∨ A=n*(n+1))
    (score : (2:ℕ)^a ≤ (n^2+2*n)^4) (height : a₀ ≤ a)
    (p t : ℕ→ℕ) (geometry : ∀ k < count, p k≤P ∧ t k≤T ∧ k+p k+t k≤P+T)
    (M B : ℕ→Finset ℕ) (w c : ℕ→ℝ)
    (mbox : ∀ k < count, M k⊆Ico (2^(t k)) (2*2^(t k)))
    (bbox : ∀ k < count, B k⊆Ico (2^(p k)) (2*2^(p k)))
    (mw : ∀ k < count, ∀ m∈M k, |w m|≤1) (bc : ∀ k < count, ∀ d∈B k, |c d|≤1)
    {rho tau : ℕ} (mcount : ∀ k < count, ((M k).card:ℝ) ≤ value tau*((2^(t k):ℕ):ℝ))
    (bcount : ∀ k < count, ((B k).card:ℝ) ≤ value rho*((2^(p k):ℕ):ℝ))
    {words : Powers} (endPowers : ValidPowers P T P a₀ words) :
    (∑ k∈range count, |halfTentRectangle n A (M k) (B k) w c|/sqrt ((n:ℝ)^2+2*n)) ≤
      heightDecay a₀ a*value (BrunD6Budget.word words rho tau)*((1-(177/250:ℝ)^count)/(1-177/250)) := by
  let endpoint := BrunD6Budget.price P T a₀ (value rho) (value tau)
  let quote := value (BrunD6Budget.word words rho tau)
  let g := heightDecay a₀ a
  have gp : 0≤g := (heightDecay_pos ..).le
  have rhoPos : 0≤value rho := by unfold value; positivity
  have tauPos : 0≤value tau := by unfold value; positivity
  have endQuoted : endpoint≤quote := BrunD6Budget.normalized_word_bound endPowers
  have fee (k : ℕ) (hk : k < count) :
      |halfTentRectangle n A (M k) (B k) w c|/sqrt ((n:ℝ)^2+2*n) ≤
        g*quote*(177/250:ℝ)^k+0 := by
    obtain ⟨pMono,tMono,room⟩ := geometry k hk
    let q := (177/250:ℝ)^k
    have qn : 0≤q := by dsimp [q]; positivity
    have part := d6_run_le_endpoint (a:=a₀) rhoPos pMono tMono room
    have decay : BrunD6Budget.price (p k) (t k) a₀ (value rho) (value tau) ≤ q*endpoint := by
      unfold endpoint BrunD6Budget.price
      exact (mul_le_mul_of_nonneg_left part (sqrt_nonneg _)).trans_eq (by dsimp [q]; ring)
    calc
      _ ≤ BrunD6Budget.price (p k) (t k) a (value rho) (value tau) :=
        BrunD6Budget.normalized hn hA score (M k) (B k) w c
          (mbox k hk) (bbox k hk) (mw k hk) (bc k hk) rhoPos tauPos (mcount k hk) (bcount k hk)
      _ ≤ g*BrunD6Budget.price (p k) (t k) a₀ (value rho) (value tau) :=
        BrunD6Budget.price_height_decay height rhoPos
      _ ≤ g*(q*endpoint) := mul_le_mul_of_nonneg_left decay gp
      _ ≤ g*(q*quote) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left endQuoted qn) gp
      _ = _ := by change g*(q*quote)=g*quote*q+0; ring
  simpa only [mul_zero,add_zero] using run_sum_le (by norm_num : (177/250:ℝ)≠1) fee

theorem d7_run_height_le_word {p t j P T J a₀ a distance : ℕ} {α β L : ℝ}
    (height : a₀≤a) (pMono : p≤P) (tMono : t≤T) (jMono : j≤J) (shift : J+p≤j+P)
    (room : distance+p+t≤P+T) (length : lengthFactor p j≤L)
    {words : Powers} {αw βw : ℕ} (endpointFitted : ValidPowers P T J a₀ words)
    (ha : α≤value αw) (hb : β≤value βw) :
    lengthFactor p j * sqrt (diagonalPart p t j a^2+positivePart p t j a α^2+negativePart p t j a β^2) ≤
      heightDecay a₀ a*((177/250:ℝ)^distance*(L/lengthFactor P J)*value (rectangleWord words αw βw)) := by
  have decrease := BrunLedger.price_height_decay true (i:=p) (r:=t) (b:=j) height α β
  have endQuote := d7_run_le_word pMono tMono jMono shift room length endpointFitted ha hb
  exact decrease.trans (mul_le_mul_of_nonneg_left endQuote (heightDecay_pos ..).le)

open Finset BrunLag BrunRectangle in
theorem halfTent_D7_run_word_height {n A p t j P T J a₀ a distance : ℕ} (hn : 1999 ≤ n)
    (hA : A=n^2 ∨ A=n*(n+1)) (shortAxis : j≤p) (score : (2:ℕ)^a≤(n^2+2*n)^4)
    (height : a₀≤a) (M B : Finset ℕ) (w c : ℕ→ℝ)
    (mbox : M⊆Ico (2^t) (2*2^t)) (bbox : B⊆Ico (2^p) (2*2^p))
    (mw : ∀ m∈M, |w m|≤1) (bc : ∀ d∈B, |c d|≤1)
    {ρ τ α β L : ℝ} (hρ : 0≤ρ) (hτ : 0≤τ) (hα : 0≤α) (hβ : 0≤β)
    (mcount : (M.card:ℝ)≤τ*((2^t:ℕ):ℝ)) (bcount : (B.card:ℝ)≤ρ*((2^p:ℕ):ℝ))
    (hpos : ∀ u∈B, ∑ d∈forwardLags B (2^j) u, positiveWeight ((2^j:ℕ):ℝ) d
      ≤ α*((2^j:ℕ):ℝ))
    (hneg : ∀ u∈B, ∑ d∈forwardLags B (2^j) u, negativeWeight ((2^j:ℕ):ℝ) d
      ≤ β*sqrt ((2^j:ℕ):ℝ))
    (pMono : p≤P) (tMono : t≤T) (jMono : j≤J) (shift : J+p≤j+P)
    (room : distance+p+t≤P+T) (length : lengthFactor p j≤L)
    {words : Powers} {αw βw : ℕ} (endpointFitted : ValidPowers P T J a₀ words)
    (ha : α≤value αw) (hb : β≤value βw) :
    |halfTentRectangle n A M B w c|/sqrt ((n:ℝ)^2+2*n) ≤
      heightDecay a₀ a*(sqrt (ρ*τ)*((177/250:ℝ)^distance*(L/lengthFactor P J)*
        value (rectangleWord words αw βw))) := by
  refine (halfTent_D7_quarter_score hn hA shortAxis score M B w c mbox bbox mw bc hρ hτ hα hβ
    mcount bcount hpos hneg).trans ?_
  exact (mul_le_mul_of_nonneg_left
    (d7_run_height_le_word height pMono tMono jMono shift room length endpointFitted ha hb)
    (sqrt_nonneg _)).trans_eq (by ring)

#print axioms d7_run_height_le_word
#print axioms halfTent_D7_run_word_height
#print axioms d6_run_sum_height

open Finset BrunLag BrunRectangle in
theorem ordinary_run_sum_height {n A t last j a₀ a count : ℕ} (hn : 1999≤n) (hA : A=n^2 ∨ A=n*(n+1))
    (score : (2:ℕ)^a≤(n^2+2*n)^4) (height : a₀≤a)
    (fits : count≤last+1) (shortAxis : j≤last+1-count)
    (M : Finset ℕ) (B : ℕ→Finset ℕ) (w c : ℕ→ℝ)
    (mbox : M⊆Ico (2^t) (2*2^t)) (bbox : ∀ k<count, B k⊆Ico (2^(last-k)) (2*2^(last-k)))
    (mw : ∀ m∈M, |w m|≤1) (bc : ∀ k<count, ∀ d∈B k, |c d|≤1)
    {rho tau : ℕ} (mcount : (M.card:ℝ)≤value tau*((2^t:ℕ):ℝ))
    (bcount : ∀ k<count, ((B k).card:ℝ)≤value rho*((2^(last-k):ℕ):ℝ))
    {words : Powers} (endPowers : ValidPowers last t j a₀ words) :
    (∑ k∈range count, |halfTentRectangle n A M (B k) w c|/sqrt ((n:ℝ)^2+2*n)) ≤
      (heightDecay a₀ a*(value (markedRectangleWord words ordinaryPositiveWord ordinaryNegativeWord rho tau)*
        (lengthFactor (last+1-count) j/lengthFactor last j)))*((1-(177/250:ℝ)^count)/(1-177/250)) := by
  let ratio := lengthFactor (last+1-count) j / lengthFactor last j
  let basic := value (rectangleWord words ordinaryPositiveWord ordinaryNegativeWord)
  let bill := value (markedRectangleWord words ordinaryPositiveWord ordinaryNegativeWord rho tau)
  let g := heightDecay a₀ a
  have gp : 0≤g := (heightDecay_pos ..).le
  have rhoPos : 0≤value rho := by unfold value; positivity
  have tauPos : 0≤value tau := by unfold value; positivity
  have ratioPos : 0≤ratio := div_nonneg (sqrt_nonneg _) (sqrt_nonneg _)
  have outer := (sqrt_le_sqrt (productWord_sound rho tau)).trans (rootWord_sound (productWord rho tau))
  have innerPos : 0≤basic := by dsimp [basic,value]; positivity
  have wordCap : sqrt (value rho*value tau)*basic≤bill :=
    (mul_le_mul_of_nonneg_right outer innerPos).trans (productWord_sound _ _)
  have fee (k : ℕ) (hk : k<count) :
      |halfTentRectangle n A M (B k) w c|/sqrt ((n:ℝ)^2+2*n) ≤ g*(bill*ratio)*(177/250:ℝ)^k+0 := by
    have jFits : j≤last-k := by omega
    have L : lengthFactor (last-k) j≤lengthFactor (last+1-count) j :=
      lengthFactor_le_run_start (by omega)
    have priced := halfTent_D7_run_word_height hn hA jFits score height M (B k) w c mbox (bbox k hk) mw (bc k hk)
      rhoPos tauPos (by norm_num : (0:ℝ)≤4/15) (by norm_num : (0:ℝ)≤4/3) mcount (bcount k hk)
      (fun _ _ => (ordinary_lag_budgets (by positivity : 0<(2:ℕ)^j)).1)
      (fun _ _ => (ordinary_lag_budgets (by positivity : 0<(2:ℕ)^j)).2)
      (Nat.sub_le _ _) (le_refl t) (le_refl j) (Nat.add_le_add_left (Nat.sub_le _ _) _)
      (by omega : k+(last-k)+t≤last+t) L endPowers ordinary_lag_words.1 ordinary_lag_words.2
    change _ ≤ g*(sqrt (value rho*value tau)*((177/250:ℝ)^k*ratio*basic)) at priced
    refine priced.trans ?_
    rw [add_zero,show g*(sqrt (value rho*value tau)*((177/250:ℝ)^k*ratio*basic)) =
      g*((sqrt (value rho*value tau)*basic)*ratio)*(177/250:ℝ)^k by ring]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right wordCap ratioPos) gp) (by positivity)
  simpa only [mul_zero,add_zero] using run_sum_le (by norm_num : (177/250:ℝ)≠1) fee

open Finset BrunLag BrunRectangle in
theorem prime_run_sum_height {n A p last j a₀ a count : ℕ} (hn : 1999≤n)
    (hA : A=n^2 ∨ A=n*(n+1)) (hp : 2≤p) (hj : 1≤j) (hjp : j≤p) (hmax : j≤4096)
    (score : (2:ℕ)^a≤(n^2+2*n)^4) (height : a₀≤a) (fits : count≤last+1)
    (M : ℕ→Finset ℕ) (B : Finset ℕ) (w c : ℕ→ℝ)
    (mbox : ∀ k<count, M k⊆Ico (2^(last-k)) (2*2^(last-k)))
    (bbox : B⊆Ico (2^p) (2*2^p)) (prime : ∀ q∈B,q.Prime)
    (mw : ∀ k<count, ∀ m∈M k, |w m|≤1) (bc : ∀ d∈B, |c d|≤1)
    {ρw τw lag : ℕ} (mcount : ∀ k<count, ((M k).card:ℝ)≤value τw*((2^(last-k):ℕ):ℝ))
    (bcount : (B.card:ℝ)≤value ρw*((2^p:ℕ):ℝ))
    {words : Powers} (endPowers : ValidPowers p last j a₀ words) (lagPower : PowerWord (-(j:ℤ)) 8 lag) :
    (∑ k∈range count, |halfTentRectangle n A (M k) B w c|/sqrt ((n:ℝ)^2+2*n)) ≤
      heightDecay a₀ a*value (markedRectangleWord words (primePositiveWord j) (primeNegativeWord j lag) ρw τw) *
        ((1-(177/250:ℝ)^count)/(1-177/250)) := by
  let α : ℝ := originalPositive j
  let β : ℝ := min (4/3) ((2:ℝ)^(-(j:ℝ)/8)+1600/(207*(j:ℝ)))
  let αw := primePositiveWord j
  let βw := primeNegativeWord j lag
  let C := markedRectangleWord words αw βw ρw τw
  let g := heightDecay a₀ a
  have gp : 0≤g := (heightDecay_pos ..).le
  have αPos : 0≤α := by
    unfold α originalPositive
    push_cast
    exact le_min (by norm_num) (mul_nonneg (by norm_num) (le_min (by norm_num) (by positivity)))
  have βPos : 0≤β := le_min (by norm_num) (by positivity)
  have ρPos : 0≤value ρw := by unfold value; positivity
  have τPos : 0≤value τw := by unfold value; positivity
  have lPos : 0<lengthFactor p j := sqrt_pos.mpr (add_pos zero_lt_one (binaryPower_pos _))
  have outer := (sqrt_le_sqrt (productWord_sound ρw τw)).trans (rootWord_sound (productWord ρw τw))
  have innerPos : 0≤value (rectangleWord words αw βw) := by unfold value; positivity
  have wordCap : sqrt (value ρw*value τw)*value (rectangleWord words αw βw)≤value C :=
    (mul_le_mul_of_nonneg_right outer innerPos).trans (productWord_sound _ _)
  have fee (k : ℕ) (hk : k<count) :
      |halfTentRectangle n A (M k) B w c|/sqrt ((n:ℝ)^2+2*n) ≤ g*value C*(177/250:ℝ)^k+0 := by
    have asQuoted := halfTent_D7_run_word_height hn hA hjp score height (M k) B w c (mbox k hk) bbox
      (mw k hk) bc ρPos τPos αPos βPos (mcount k hk) bcount
      (fun _ hu => (prime_lag_budgets hp hj hjp hmax bbox prime hu).1)
      (fun _ hu => (prime_lag_budgets hp hj hjp hmax bbox prime hu).2)
      (le_refl p) (Nat.sub_le _ _) (le_refl j) (le_refl (j+p))
      (by omega : k+p+(last-k)≤p+last) (le_refl (lengthFactor p j))
      endPowers (primePositiveWord_sound hj) (primeNegativeWord_sound hj lagPower)
    rw [div_self lPos.ne',mul_one] at asQuoted
    refine asQuoted.trans ?_
    rw [add_zero,show g*(sqrt (value ρw*value τw)*((177/250:ℝ)^k*value (rectangleWord words αw βw)))=
      g*(sqrt (value ρw*value τw)*value (rectangleWord words αw βw))*(177/250:ℝ)^k by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left wordCap gp) (by positivity)
  simpa only [mul_zero,add_zero] using run_sum_le (by norm_num : (177/250:ℝ)≠1) fee

#print axioms ordinary_run_sum_height
#print axioms prime_run_sum_height

end OppermannP2.D9CoarseProfile
