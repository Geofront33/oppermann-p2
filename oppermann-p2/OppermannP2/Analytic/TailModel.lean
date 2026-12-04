import LegendreP2.MainTerm
import Mathlib.Analysis.Complex.ExponentialBounds
import OppermannP2.SievePointwise

namespace OppermannP2.TailModel

open Real MeasureTheory LegendreP2.MainTerm

noncomputable section

private abbrev u : ℝ := 31/250
private abbrev G : ℝ := 11/20
private abbrev β : ℝ := 14/29
private abbrev b : ℝ := 263/125
private abbrev v : ℝ := 1/b
private abbrev t₃ : ℝ := G-3*u
private abbrev τ : ℝ := 2*β-G

/-- The three branches of the marked-prime cost integrated in the
large-parameter main term. The measure has density `1/t`. -/
def markedIntegral : ℝ :=
  (∫ t in u..t₃, (1-b*t)/(t*((G-t)/u))*(1+(((G-t)/u)-3)^2/4)) +
  (∫ t in t₃..τ, (1-b*t)/(t*((G-t)/u))) +
  (∫ t in τ..v, (1-b*t)/(t*(2*(β-t)/u)))

private theorem firstIntegral :
    (∫ t in u..t₃, (1-b*t)/(t*((G-t)/u))*(1+(((G-t)/u)-3)^2/4)) =
      13*u/4 * J G b u t₃ +
        ((G-6*u)*(log (t₃/u)-b*(t₃-u)) - ((t₃-u)-b*(t₃^2-u^2)/2))/(4*u) := by
  let F : ℝ → ℝ := fun t =>
    (13*u/4)*((log t+(G*b-1)*log (G-t))/G) +
      ((G-6*u)*(log t-b*t)-(t-(b/2)*t^2))/(4*u)
  have split : u ≤ t₃ := by norm_num
  have domain (t : ℝ) (ht : t ∈ Set.uIcc u t₃) : 0 < t ∧ 0 < G-t := by
    rw [Set.uIcc_of_le split] at ht
    exact ⟨(by norm_num : 0<u).trans_le ht.1,
      sub_pos.mpr (ht.2.trans_lt (by norm_num : t₃<G))⟩
  have der (t : ℝ) (ht : t ∈ Set.uIcc u t₃) :
      HasDerivAt F ((1-b*t)/(t*((G-t)/u))*(1+(((G-t)/u)-3)^2/4)) t := by
    obtain ⟨ht0, hgt⟩ := domain t ht
    have logt := Real.hasDerivAt_log ht0.ne'
    have logg := ((hasDerivAt_const t G).sub (hasDerivAt_id t)).log hgt.ne'
    have gt := ((logt.add (logg.const_mul (G*b-1))).div_const G).const_mul (13*u/4)
    have lt := (logt.sub ((hasDerivAt_id t).const_mul b)).const_mul (G-6*u)
    have poly := (hasDerivAt_id t).sub (((hasDerivAt_id t).pow 2).const_mul (b/2))
    apply (gt.add ((lt.sub poly).div_const (4*u))).congr_deriv
    simp only [Pi.sub_apply, id_eq]
    have hp : (11:ℝ)-t*20 ≠ 0 := by
      change (0:ℝ) < 11/20-t at hgt
      linarith only [hgt]
    field_simp [ht0.ne', hgt.ne', hp]
    ring
  have cont : ContinuousOn (fun t => (1-b*t)/(t*((G-t)/u))*(1+(((G-t)/u)-3)^2/4))
      (Set.uIcc u t₃) := by
    intro t ht
    obtain ⟨ht0, hgt⟩ := domain t ht
    have hu : 0 < u := by norm_num
    fun_prop (disch := positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt der cont.intervalIntegrable,
    J_eq (by norm_num : 0<u) split (by norm_num : t₃<G)]
  unfold F
  rw [log_div (by norm_num : t₃ ≠ 0) (by norm_num : u ≠ 0),
    log_div (by norm_num : G-t₃ ≠ 0) (by norm_num : G-u ≠ 0)]
  ring

/-- Exact integral reduction, with the normalization used in the paper. -/
theorem markedIntegral_eq :
    markedIntegral =
      13*u/4 * J G b u t₃ +
        ((G-6*u)*(log (t₃/u)-b*(t₃-u)) - ((t₃-u)-b*(t₃^2-u^2)/2))/(4*u) +
      u * J G b t₃ τ + (u/2) * J β b τ v := by
  unfold markedIntegral
  rw [firstIntegral]
  have eq₂ : (∫ t in t₃..τ, (1-b*t)/(t*((G-t)/u))) = u * J G b t₃ τ := by
    unfold J
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : t₃ ≤ τ)] at ht
    have h₀ : 0 < t := (by norm_num : 0 < t₃).trans_le ht.1
    have hG : 0 < G-t := sub_pos.mpr (ht.2.trans_lt (by norm_num : τ < G))
    field_simp [h₀.ne', hG.ne']
  have eq₃ : (∫ t in τ..v, (1-b*t)/(t*(2*(β-t)/u))) = (u/2) * J β b τ v := by
    unfold J
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : τ ≤ v)] at ht
    have h₀ : 0 < t := (by norm_num : 0 < τ).trans_le ht.1
    have hβ : 0 < β-t := sub_pos.mpr (ht.2.trans_lt (by norm_num : v < β))
    field_simp [h₀.ne', hβ.ne']
  rw [eq₂, eq₃]

/-- The upper enclosure of the marked integral used before adding the
reciprocal-prime error. All logarithm certificates use rational arithmetic. -/
theorem markedIntegral_lt : markedIntegral < 0.245921819 := by
  have h₁ := log_bounds (89/62) (0.361501984686) (0.361501984688) 32
    (by norm_num) (by decide +kernel) (by decide +kernel)
  have h₂ := log_bounds (71/62) (0.135545491995) (0.135545491997) 32
    (by norm_num) (by decide +kernel) (by decide +kernel)
  have h₃ := log_bounds (6025/2581) (0.847740558639) (0.847740558641) 32
    (by norm_num) (by decide +kernel) (by decide +kernel)
  have h₄ := log_bounds (899/325) (1.017457852141) (1.017457852143) 32
    (by norm_num) (by decide +kernel) (by decide +kernel)
  have h₅ := log_bounds (72500/63383) (0.134390875173) (0.134390875175) 32
    (by norm_num) (by decide +kernel) (by decide +kernel)
  have h₆ := log_bounds (3419/380) (2.196932136918) (2.196932136920) 80
    (by norm_num) (by decide +kernel) (by decide +kernel)
  push_cast at h₁ h₂ h₃ h₄ h₅ h₆
  have w₁ : log ((G-t₃)/(G-u)) = -log (71/62) := by
    rw [← log_inv]
    congr 1
    norm_num
  have w₂ : log ((G-τ)/(G-t₃)) = -log (899/325) := by
    rw [← log_inv]
    congr 1
    norm_num
  have w₃ : log ((β-v)/(β-τ)) = -log (3419/380) := by
    rw [← log_inv]
    congr 1
    norm_num
  rw [markedIntegral_eq, J_eq (i:=u) (j:=t₃) (c:=G) (by norm_num) (by norm_num) (by norm_num),
    J_eq (i:=t₃) (j:=τ) (c:=G) (by norm_num) (by norm_num) (by norm_num),
    J_eq (i:=τ) (j:=v) (c:=β) (by norm_num) (by norm_num) (by norm_num), w₁, w₂, w₃,
    show t₃/u = (89:ℝ)/62 by norm_num,
    show τ/t₃ = (6025:ℝ)/2581 by norm_num,
    show v/τ = (72500:ℝ)/63383 by norm_num]
  rcases h₁ with ⟨e₁,e₁'⟩
  rcases h₂ with ⟨e₂,e₂'⟩
  rcases h₃ with ⟨e₃,e₃'⟩
  rcases h₄ with ⟨e₄,e₄'⟩
  rcases h₅ with ⟨e₅,e₅'⟩
  rcases h₆ with ⟨e₆,e₆'⟩
  norm_num at *
  linarith only [e₁,e₁',e₂,e₂',e₃,e₃',e₄,e₄',e₅,e₅',e₆,e₆']


/-- The two integer counts in (A15) fit in its exponential allowance.
This checks the allowance on the stated counts. -/
theorem small_choice_count_bound :
    (9386608846727572183394169700:ℝ)+9572615355559486145036148486 < exp 65.2 := by
  have e : (2.7182818283:ℝ)^65 ≤ exp 65 := calc
    _ ≤ (exp 1)^65 := pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le _
    _ = _ := by rw [← exp_nat_mul]; norm_num
  have e' : 1.2 ≤ exp 0.2 := by linarith only [add_one_le_exp 0.2]
  rw [show (65.2:ℝ) = 65 + 0.2 by norm_num, exp_add]
  exact (by norm_num : _ < (2.7182818283:ℝ)^65*1.2).trans_le
    (mul_le_mul e e' (by norm_num) (exp_pos _).le)

private abbrev s₀ : ℝ := 275/62

private theorem exp_factor : exp (2-s₀) < 0.087555371295 := by
  rw [show 2-s₀ = -(151/(62:ℝ)) by norm_num, exp_neg, ← one_div, div_lt_iff₀ (exp_pos _)]
  have h := Real.sum_le_exp_of_nonneg (x:=151/(62:ℝ)) (by norm_num) 24
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left h (by norm_num))
  norm_num [Finset.sum_range_succ, Nat.factorial_succ]

/-- Arithmetic of the unbounded model's ordinary lower mean and marked
cost. The hypotheses are the analytic bounds preceding the final model
estimate. -/
theorem base_less_cost_gt {c aMinus cost : ℝ} (hc : 3.562 ≤ c)
    (ha : c * log (s₀-1)/s₀ - 0.00012*140*(3/s₀)*exp (2-s₀) ≤ aMinus)
    (hcost : cost ≤ 1.000001*(c+0.00012*272)*0.245922) :
    0.0031447564 < 0.896*aMinus - cost := by
  have logs := log_bounds (213/62) 1.234157780664 1.234157780665 45
    (by norm_num) (by decide +kernel) (by decide +kernel)
  push_cast at logs
  have l : (1.234157780664:ℝ) < log (s₀-1) := by
    rw [show s₀-1 = (213:ℝ)/62 by norm_num]
    exact logs.1
  have lc : 0 ≤ c := by linarith only [hc]
  have lg := mul_le_mul_of_nonneg_left l.le lc
  have correction := mul_le_mul_of_nonneg_left exp_factor.le
    (by norm_num : (0:ℝ) ≤ 0.00012*140*(3/s₀))
  have positive : (0:ℝ) ≤ 0.896*1.234157780664/s₀ - 1.000001*0.245922 := by norm_num
  have cmin := mul_le_mul_of_nonneg_left hc positive
  norm_num at *
  linarith only [ha,hcost,lg,correction,cmin]

/-- The exact reciprocal model expression after removal of the interval
length and the Euler product. Its form applies to each actual half. -/
def mean (sMinus sPlus aMinus aPlus cost : ℝ) : ℝ :=
  sPlus*((3-b)*aMinus-cost)-(3-b)*(sPlus-sMinus)*aPlus

/-- Combine the large-height ordinary and marked estimates with the small
prime mean bounds of (A15). -/
theorem large_model_floor {sMinus sPlus aMinus aPlus cost c : ℝ}
    (hsMin : 0.998621 ≤ sMinus) (hsOrder : sMinus ≤ sPlus)
    (hsOne : 1 ≤ sPlus) (hsMax : sPlus ≤ 1.001405)
    (hcMin : 3.562 ≤ c) (hcMax : c ≤ 3.563)
    (haMinus : c * log (s₀-1)/s₀ - 0.00012*140*(3/s₀)*exp (2-s₀) ≤ aMinus)
    (haPlus : aPlus ≤ c/3 + 0.00012*136)
    (hcost : cost ≤ 1.000001*(c+0.00012*272)*0.245922) :
    0.00014584 < mean sMinus sPlus aMinus aPlus cost := by
  have core := base_less_cost_gt hcMin haMinus hcost
  have apos : aPlus ≤ 1.204 := by linarith only [haPlus,hcMax]
  have part₁ := mul_lt_mul_of_pos_left core (by linarith only [hsOne] : 0 < sPlus)
  have part₂ := mul_le_mul_of_nonneg_left apos
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 0.896) (sub_nonneg.mpr hsOrder))
  have diff : sPlus*0.0031447564 - (0.896*(sPlus-sMinus))*1.204 <
      sPlus*(0.896*aMinus-cost) - (0.896*(sPlus-sMinus))*aPlus := by
    linarith only [part₁, part₂]
  have lo₁ := mul_le_mul_of_nonpos_right hsMax
    (by norm_num : (0.0031447564:ℝ)-0.896*1.204 ≤ 0)
  have lo₂ := mul_le_mul_of_nonneg_right hsMin (by norm_num : (0:ℝ) ≤ 0.896*1.204)
  calc
    _ < 1.001405*(0.0031447564-0.896*1.204)+0.998621*(0.896*1.204) := by norm_num
    _ ≤ sPlus*(0.0031447564-0.896*1.204)+sMinus*(0.896*1.204) := add_le_add lo₁ lo₂
    _ = sPlus*0.0031447564-(0.896*(sPlus-sMinus))*1.204 := by ring
    _ < _ := by
      unfold mean
      norm_num at diff ⊢
      exact diff


open Finset

/-- Replacing the count of multiples of `p*e*d` by its main term `H/(p*e*d)`
and dividing by `H*Vsmall*Vordinary` gives two normalized reciprocal means.
This identity holds for both actual half-window lengths. -/
theorem normalize_reciprocal_sum (small ordinary : Finset ℕ) (S R : ℕ → ℝ)
    (p H : ℕ) {Vs Vo : ℝ} (hH : 0 < H) (hs : 0 < Vs) (ho : 0 < Vo) :
    (∑ e ∈ small, ∑ d ∈ ordinary, (H:ℝ)/((p*e*d:ℕ):ℝ)*S e*R d) / ((H:ℝ)*Vs*Vo) =
      (1/(p:ℝ)) * ((∑ e ∈ small, S e/e)/Vs) * ((∑ d ∈ ordinary, R d/d)/Vo) := by
  have reindex :
      (∑ e ∈ small, ∑ d ∈ ordinary, (H:ℝ)/((p*e*d:ℕ):ℝ)*S e*R d) =
      ((H:ℝ)/(p:ℝ)) * (∑ e ∈ small, S e/e) * (∑ d ∈ ordinary, R d/d) := by
    conv_rhs => rw [mul_comm ((H:ℝ)/(p:ℝ)), mul_assoc, sum_mul]
    apply sum_congr rfl
    intro e he
    conv_rhs => rw [← mul_assoc, mul_sum]
    apply sum_congr rfl
    intro d hd
    simp only [Nat.cast_mul, div_eq_mul_inv, mul_inv]
    ring
  rw [reindex]
  field_simp [show (H:ℝ) ≠ 0 by exact_mod_cast hH.ne', hs.ne', ho.ne']

/-- The exact Richert weight of the hard-window tail proof. -/
def hardWeight (X : ℝ) (m : ℕ) : ℝ :=
  3-b - ∑ p ∈ m.primeFactors, max 0 (1-b*log (p:ℝ)/log X)

theorem hardWeight_le_one (X : ℝ) (m : ℕ) : hardWeight X m ≤ 1 := by
  unfold hardWeight
  have h : (0:ℝ) ≤ ∑ p ∈ m.primeFactors, max 0 (1-b*log (p:ℝ)/log X) :=
    sum_nonneg (fun _ _ => le_max_left _ _)
  norm_num at *
  linarith only [h]

/-- Positive hard-window weight on a squarefree integer at most `X`
forces at most two prime factors. -/
theorem isP2_of_hardWeight_pos {X : ℝ} {m : ℕ}
    (hm : 1 < m) (hmX : (m:ℝ) ≤ X) (hsq : Squarefree m) (hw : 0 < hardWeight X m) : IsP2 m := by
  have m1 : (1:ℝ) < m := by exact_mod_cast hm
  have m0 : 0 < (m:ℝ) := by linarith only [m1]
  have lX : 0 < log X := log_pos (m1.trans_le hmX)
  have lm : log (m:ℝ) ≤ log X := log_le_log m0 hmX
  have clog : ∑ p ∈ m.primeFactors, log (p:ℝ) = log (m:ℝ) := by
    rw [← log_prod (fun p hp => Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero),
      ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsq]
  have card : m.primeFactors.card = m.primeFactorsList.length := by
    exact List.toFinset_card_of_nodup hsq.nodup_primeFactorsList
  apply SievePointwise.squarefree_isP2_of_length hm hsq
  by_contra! hlen
  have c : (3:ℝ) ≤ m.primeFactors.card := by
    rw [card]
    exact_mod_cast (show 3 ≤ m.primeFactorsList.length by omega)
  have debit : (m.primeFactors.card:ℝ)-b*log (m:ℝ)/log X ≤
      ∑ p ∈ m.primeFactors, max 0 (1-b*log (p:ℝ)/log X) := by
    calc
      _ = ∑ p ∈ m.primeFactors, (1-b*log (p:ℝ)/log X) := by
        rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, ← sum_div, ← mul_sum, clog]
      _ ≤ _ := sum_le_sum (fun p _ => le_max_right _ _)
  have ratio : b*log (m:ℝ)/log X ≤ b := by
    apply (div_le_iff₀ lX).mpr
    exact mul_le_mul_of_nonneg_left lm (by norm_num)
  unfold hardWeight at hw
  linarith only [debit, ratio, c, hw]

/-- Convert a hard-window weighted lower bound into a witness. The count of
nonsquarefree terms may be bounded separately by the square-divisor lemma. -/
theorem witness_of_hardWeight {X : ℝ} (s : Finset ℕ)
    (hmin : ∀ m ∈ s, 1 < m) (hmax : ∀ m ∈ s, (m:ℝ) ≤ X)
    (hsum : ((s.filter fun m => ¬ Squarefree m).card:ℝ) < ∑ m ∈ s, hardWeight X m) :
    ∃ m ∈ s, IsP2 m := by
  classical
  by_contra! h
  have steps : ∀ m ∈ s, hardWeight X m ≤ (if ¬ Squarefree m then 1 else 0) := by
    intro m hm
    by_cases hsq : Squarefree m
    · rw [ite_eq_right (not_not.mpr hsq)]
      by_contra! hw
      exact h m hm (isP2_of_hardWeight_pos (hmin m hm) (hmax m hm) hsq hw)
    · rw [ite_eq_left hsq]
      exact hardWeight_le_one X m
  have total := sum_le_sum steps
  rw [← sum_filter] at total
  simp only [sum_const, nsmul_eq_mul, mul_one] at total
  exact (not_lt_of_ge total) hsum


/-- The actual integer endpoints used by the floor-discrepancy proof.
The upper endpoint is included, so it is one less than the open endpoint. -/
def ends (n : ℕ) (right : Bool) : ℕ × ℕ :=
  if right then (n*(n+1), (n+1)^2-1) else (n^2, n*(n+1)-1)

private theorem half_endpoints {n : ℕ} (hn : 199 ≤ n) (r : Bool) :
    let (A,X) := ends n r
    n^2 ≤ A ∧ A < X ∧ X < (n+1)^2 ∧ n-1 ≤ X-A := by
  have id : (n+1)^2 = n^2 + 2*n + 1 := by ring
  cases r <;> simp only [ends, Bool.false_eq_true, ↓reduceIte, Nat.mul_add, Nat.mul_one, id, pow_two] <;> omega

private theorem half_length {n : ℕ} (hn : 199 ≤ n) (r : Bool) :
    (99/100:ℝ)*((n:ℝ)+1) ≤ (((ends n r).2-(ends n r).1:ℕ):ℝ) := by
  have h := (half_endpoints hn r).2.2.2
  have castWidth : ((n-1:ℕ):ℝ) ≤ (((ends n r).2-(ends n r).1:ℕ):ℝ) := by exact_mod_cast h
  rw [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one] at castWidth
  have hn' : (199:ℝ) ≤ n := by exact_mod_cast hn
  linarith only [castWidth, hn']

/-- The endpoint and length hypotheses needed to transfer the two
tail envelopes from consecutive squares to either Oppermann half. -/
theorem half_geometry {n : ℕ} (hn : 199 ≤ n) (right : Bool) :
    let (A,X) := ends n right
    A < X ∧ (X:ℝ)/2 ≤ A ∧ (99/100:ℝ)*sqrt (X:ℝ) < ((X-A:ℕ):ℝ) := by
  obtain ⟨hA,hAX,hX,_⟩ := half_endpoints hn right
  dsimp only
  let A := (ends n right).1
  let X := (ends n right).2
  change A<X ∧ (X:ℝ)/2 ≤ A ∧ (99/100:ℝ)*sqrt (X:ℝ) < ((X-A:ℕ):ℝ)
  have hn' : (199:ℝ) ≤ n := by exact_mod_cast hn
  have al : (n:ℝ)^2 ≤ A := by exact_mod_cast hA
  have xx : (X:ℝ) < ((n:ℝ)+1)^2 := by exact_mod_cast hX
  have ar : (X:ℝ)/2 ≤ A := by
    have s : 0 ≤ ((n:ℝ)-199)^2 := sq_nonneg _
    nlinarith only [al, xx, hn', s]
  have root := (sqrt_lt' (by linarith only [hn'] : (0:ℝ) < n+1)).mpr xx
  exact ⟨hAX, ar, (mul_lt_mul_of_pos_left root (by norm_num)).trans_le (half_length hn right)⟩

/-- Rough integers in the actual hard interval `(A,X]`. -/
def hardSupport (A X : ℕ) (z : ℝ) : Finset ℕ := by
  classical
  exact (Ioc A X).filter (fun m => ∀ p ∈ m.primeFactors, z ≤ (p:ℝ))

/-- The actual left and right hard-interval witnesses from positive
weighted mass after the nonsquarefree deduction in each half. -/
theorem holdsAt_of_hardWeight_sums {n : ℕ} (hn : 2 ≤ n) (zl zr : ℝ)
    (hleft : let (A,X) := ends n false
      let s := hardSupport A X zl
      ((s.filter fun m => ¬Squarefree m).card:ℝ) < ∑ m ∈ s, hardWeight (X:ℝ) m)
    (hright : let (A,X) := ends n true
      let s := hardSupport A X zr
      ((s.filter fun m => ¬Squarefree m).card:ℝ) < ∑ m ∈ s, hardWeight (X:ℝ) m) :
    HoldsAt n := by
  classical
  have build (r : Bool) (z : ℝ)
      (hw : let (A,X) := ends n r
        let s := hardSupport A X z
        ((s.filter fun m => ¬Squarefree m).card:ℝ) < ∑ m ∈ s, hardWeight (X:ℝ) m) :
      ∃ m : ℕ, (ends n r).1 < m ∧ m ≤ (ends n r).2 ∧ IsP2 m := by
    let A := (ends n r).1
    let X := (ends n r).2
    let s := hardSupport A X z
    have alow : n^2 ≤ A := by
      cases r
      · simp [A, ends]
      · simpa [A, ends] using (nested_endpoints n).1
    have sz (m : ℕ) (hm : m ∈ s) : A < m ∧ m ≤ X :=
      mem_Ioc.mp (mem_filter.mp hm).1
    have hmin (m : ℕ) (hm : m ∈ s) : 1 < m :=
      (Nat.one_le_pow 2 n (by omega)).trans_lt (alow.trans_lt (sz m hm).1)
    have hmax (m : ℕ) (hm : m ∈ s) : (m:ℝ) ≤ X := by exact_mod_cast (sz m hm).2
    obtain ⟨m, ms, p2⟩ := witness_of_hardWeight s hmin hmax hw
    exact ⟨m, (sz m ms).1, (sz m ms).2, p2⟩
  obtain ⟨m, hml, hmu, hmp⟩ := build false zl hleft
  obtain ⟨k, hkl, hku, hkp⟩ := build true zr hright
  simp [ends] at hml hmu hkl hku
  have lpos := Nat.mul_pos (show 0<n by omega) (Nat.succ_pos n)
  have rpos := pow_pos (Nat.succ_pos n) 2
  exact ⟨⟨m,hml,by omega,hmp⟩,⟨k,hkl,by omega,hkp⟩⟩


private theorem square_error_scalar {L : ℝ} (hL : 2490 ≤ L) :
    L/4*(1/(exp (u*L)-1)+(200/99)*exp (-L/6)) < 0.000001 := by
  have lpos : 0 < L := by linarith only [hL]
  have le₁ := pow_div_factorial_le_exp (u*L) (by positivity) 5
  have le₂ := pow_div_factorial_le_exp (L/6) (by positivity) 5
  norm_num [Nat.factorial_succ] at le₁ le₂
  change (u*L)^5/120 ≤ exp (u*L) at le₁
  have hbig : (240:ℝ) ≤ (u*L)^5 := by
    refine (by norm_num : (240:ℝ) ≤ (u*2490)^5).trans ?_
    gcongr
  have le₁' : (u*L)^5/240 ≤ exp (u*L)-1 := by
    have arith (x y : ℝ) (hx : 240 ≤ x) (hy : x/120 ≤ y) : x/240 ≤ y-1 := by
      linarith only [hx,hy]
    exact arith _ _ hbig le₁
  have e₁ : L/4/(exp (u*L)-1) ≤ 60/(u^5*L^4) := by
    calc
      _ ≤ L/4/((u*L)^5/240) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) le₁'
      _ = _ := by field_simp [lpos.ne']; ring
  have e₂ : L/4*((200/99)*exp (-L/6)) ≤ (200/99)*(30*6^5)/L^4 := by
    rw [show -L/6 = -(L/6) by ring, exp_neg]
    have inv := inv_anti₀ (by positivity : (0:ℝ) < (L/6)^5/120) le₂
    calc
      _ ≤ L/4*((200/99)*((L/6)^5/120)⁻¹) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left inv (by norm_num)) (by positivity)
      _ = _ := by field_simp [lpos.ne']; ring
  have p := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2490) hL 4
  have a := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 60)
    (by norm_num : (0:ℝ) < u^5*2490^4) (mul_le_mul_of_nonneg_left p (by norm_num : 0 ≤ u^5))
  have b := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ (200/99)*(30*6^5))
    (by norm_num : (0:ℝ) < 2490^4) p
  rw [mul_add, show L/4*(1/(exp (u*L)-1)) = L/4/(exp (u*L)-1) by ring]
  exact ((add_le_add e₁ e₂).trans (add_le_add a b)).trans_lt (by norm_num)

/-- The square-factor deduction after dividing by the actual half-window
length and the sieve product. Only the lower bound `4 / log X < V` is needed. -/
theorem normalized_square_loss {n : ℕ} (hn : 199 ≤ n) (r : Bool) {V : ℝ}
    (hL : 2490 ≤ log ((ends n r).2:ℝ)) (hV : 4/log ((ends n r).2:ℝ) < V) :
    let (A,X) := ends n r
    let z := exp (u*log (X:ℝ))
    (((hardSupport A X z).filter fun m => ¬Squarefree m).card:ℝ) / ((X-A:ℕ):ℝ) / V
      < 0.000001 := by
  classical
  let A := (ends n r).1
  let X := (ends n r).2
  let H := X-A
  let L := log (X:ℝ)
  let z := exp (u*L)
  let bad := (hardSupport A X z).filter fun m => ¬Squarefree m
  change (bad.card:ℝ)/(H:ℝ)/V < 0.000001
  obtain ⟨ha,hax,hxx,_⟩ := half_endpoints hn r
  have high : 2490 ≤ L := hL
  have lp : 0 < L := by linarith only [high]
  have hp : (0:ℝ) < H := by exact_mod_cast Nat.sub_pos_of_lt hax
  have zp : 1 < z := one_lt_exp_iff.mpr (mul_pos (by norm_num) lp)
  have pos : 0 < V := (by positivity : 0 < 4/L).trans hV
  have hb (m : ℕ) (hm : m ∈ bad) : (A < m ∧ m ≤ X) ∧
      (∀ p ∈ m.primeFactors, z ≤ (p:ℝ)) ∧ ¬Squarefree m := by
    obtain ⟨hr, hsq⟩ := mem_filter.mp hm
    obtain ⟨hi, hs⟩ := mem_filter.mp hr
    exact ⟨mem_Ioc.mp hi, hs, hsq⟩
  have counts := SieveSquareLoss.rough_nonsquarefree_card zp bad
    (fun m hm => ⟨ha.trans_lt (hb m hm).1.1, (hb m hm).1.2.trans_lt hxx⟩)
    (fun m hm => ⟨(hb m hm).1.1, (hb m hm).1.2.trans (by change X ≤ A+(X-A); omega)⟩)
    (fun m hm p hp' hd => (hb m hm).2.1 p (Nat.mem_primeFactors.mpr
      ⟨hp',hd,(show m≠0 by have := (hb m hm).1.1; omega)⟩))
    (fun m hm => (hb m hm).2.2)
  let C : ℝ := (n:ℝ)+1
  have cp : 0 < C := by dsimp [C]; positivity
  have maxX : (X:ℝ) ≤ C^2 := by
    dsimp [C]
    exact_mod_cast hxx.le
  have xp : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X from Nat.zero_le A |>.trans_lt hax)
  have maxC : C ≤ (100/99)*(H:ℝ) := by
    have h := half_length hn r
    change (99/100:ℝ)*C ≤ H at h
    linarith only [h]
  have cube : ((n^2+2*n:ℕ):ℝ)^(1/3:ℝ) ≤ C * exp (-L/6) := by
    have same : (C^2)^(1/3:ℝ) = C*exp (-(log (C^2))/6) := calc
      _ = exp (log (C^2)*(1/3:ℝ)) := rpow_def_of_pos (by positivity) _
      _ = exp (log C + -(log (C^2))/6) := by
        congr 1
        rw [log_pow]
        push_cast
        ring
      _ = _ := by rw [exp_add, exp_log cp]
    have logs : L ≤ log (C^2) := log_le_log xp maxX
    calc
      _ ≤ (C^2)^(1/3:ℝ) := by
        apply rpow_le_rpow (by positivity) _ (by norm_num)
        dsimp [C]
        push_cast
        nlinarith
      _ ≤ _ := same.trans_le (mul_le_mul_of_nonneg_left
        (exp_le_exp.mpr (by linarith only [logs])) cp.le)
  have hc : (bad.card:ℝ)/H ≤ 1/(z-1)+(200/99)*exp (-L/6) := by
    apply (div_le_iff₀ hp).mpr
    have tail := mul_le_mul_of_nonneg_right maxC (exp_pos (-L/6)).le
    calc
      _ ≤ (H:ℝ)/(z-1)+2*(((n^2+2*n:ℕ):ℝ)^(1/3:ℝ)) := counts
      _ ≤ (H:ℝ)/(z-1)+2*((100/99)*(H:ℝ)*exp (-L/6)) := by
        have h := cube.trans tail
        linarith only [h]
      _ = _ := by ring
  have kv : 1/V ≤ L/4 := by
    have d := inv_anti₀ (by positivity : (0:ℝ) < 4/L) hV.le
    simpa only [one_div, inv_div] using d
  calc
    _ ≤ (1/(z-1)+(200/99)*exp (-L/6))/V := div_le_div_of_nonneg_right hc pos.le
    _ = (1/V)*(1/(z-1)+(200/99)*exp (-L/6)) := by ring
    _ ≤ (L/4)*(1/(z-1)+(200/99)*exp (-L/6)) :=
      mul_le_mul_of_nonneg_right kv (by positivity)
    _ < _ := square_error_scalar high


set_option exponentiation.threshold 1024 in
/-- The integer start of the tail puts both actual upper endpoints at
logarithmic height at least 2490. -/
theorem tail_log_cutoff {n : ℕ} (hn : 5*10^540 ≤ n) (r : Bool) :
    2490 ≤ log ((ends n r).2:ℝ) := by
  have hn' : 199 ≤ n := (by norm_num : 199 ≤ 5*10^540).trans hn
  have low : n^2 ≤ (ends n r).2 :=
    (half_endpoints hn' r).1.trans (half_endpoints hn' r).2.1.le
  have l₅ := (log_bounds (5/4) 0.22314 0.22315 16
    (by norm_num) (by decide +kernel) (by decide +kernel)).1
  push_cast at l₅
  have log5 : log 5 = log (5/4)+2*log 2 := calc
    _ = log ((5/4)*2^2) := congrArg log (by norm_num)
    _ = _ := by
      rw [log_mul (by norm_num) (by norm_num), log_pow]
      push_cast
      rfl
  have log10 : log 10 = log 5+log 2 := by
    rw [show (10:ℝ) = 5*2 by norm_num, log_mul (by norm_num) (by norm_num)]
  have hbase : (2490:ℝ) ≤ log (((5:ℝ)*10^540)^2) := by
    rw [log_pow, log_mul (by norm_num) (pow_ne_zero _ (by norm_num)), log_pow, log10, log5]
    push_cast
    linarith only [l₅, log_two_gt_d9]
  have castn : (5:ℝ)*10^540 ≤ n := by exact_mod_cast hn
  have castx : (n:ℝ)^2 ≤ (ends n r).2 := by exact_mod_cast low
  exact hbase.trans (log_le_log (by positivity)
    ((pow_le_pow_left₀ (by positivity) castn 2).trans castx))


/-- End-to-end transfer of the two normalized weighted lower bounds to
the two actual open intervals. The only numerical loss in this step is
the checked square-factor deduction. -/
theorem holdsAt_of_normalized_hardWeight {n : ℕ} (hn : 199 ≤ n)
    (V : Bool → ℝ)
    (height : ∀ r, 2490 ≤ log ((ends n r).2:ℝ))
    (density : ∀ r, 4/log ((ends n r).2:ℝ) < V r)
    (mass : ∀ r, let (A,X) := ends n r
      let s := hardSupport A X (exp (u*log (X:ℝ)))
      0.000001 < (∑ m ∈ s, hardWeight (X:ℝ) m)/((X-A:ℕ):ℝ)/(V r)) :
    HoldsAt n := by
  have oneHalf (r : Bool) : let (A,X) := ends n r
      let s := hardSupport A X (exp (u*log (X:ℝ)))
      ((s.filter fun m => ¬Squarefree m).card:ℝ) < ∑ m ∈ s, hardWeight (X:ℝ) m := by
    classical
    have scale₁ : (0:ℝ) < ((ends n r).2-(ends n r).1:ℕ) := by
      exact_mod_cast Nat.sub_pos_of_lt (half_endpoints hn r).2.1
    have lp : 0 < log ((ends n r).2:ℝ) := by linarith only [height r]
    have scale₂ : 0 < V r := (by positivity : (0:ℝ) < 4/log ((ends n r).2:ℝ)).trans (density r)
    have lower := (normalized_square_loss hn r (height r) (density r)).trans (mass r)
    dsimp only at lower ⊢
    exact (div_lt_div_iff_of_pos_right scale₁).mp ((div_lt_div_iff_of_pos_right scale₂).mp lower)
  exact holdsAt_of_hardWeight_sums (by omega) _ _ (oneHalf false) (oneHalf true)

end
end OppermannP2.TailModel
