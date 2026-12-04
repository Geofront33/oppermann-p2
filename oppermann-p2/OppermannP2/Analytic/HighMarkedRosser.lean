import OppermannP2.Analytic.BrunMarkedUpstream
import OppermannP2.FineD9

/-! Exact upper Rosser expansion and main-term word for an arbitrary
analytic marked block in the high D9 pilot. -/

namespace OppermannP2.HighMarkedRosser

open Finset Real SievePointwise BrunBudget
open LegendreP2 DyadicPrimeMass
open Rosser hiding value
open HalfTable (quarterPrefix halfTableVolume)
open BrunMarkedAdapter (sieveSign CoversRough)
open private BrunMarkedAdapter.cofactor_upper BrunMarkedAdapter.upperCofactor
  BrunMarkedAdapter.divisorMass from OppermannP2.Analytic.BrunMarkedAdapter
open private BrunMarkedUpstream.evaluate_indicator BrunMarkedUpstream.sign_eq
  from OppermannP2.Analytic.BrunMarkedUpstream
open scoped Classical

noncomputable section

def steps (Z : ℕ) : List SieveStep := ScoredSieve.atThreshold Z (boundary Z)

def upperModuli (Z j : ℕ) : Finset ℕ := Rosser.moduli (steps Z) true j

def reciprocal (Z j : ℕ) : ℝ :=
  (Rosser.evaluate (fun s => (s.prime:ℝ)⁻¹) (steps Z)).upper j

def weight (Y p : ℕ) : ℝ := max 0 ((Y:ℝ)-score p)/Y

def harmonicWord (Y lo hi e : ℕ) : ℕ :=
  productWord (FinePrimeMass.weightedUpper unit lo hi (4*Y)) (unit+e)

private theorem step_mem {Z : ℕ} {s : SieveStep} (h : s ∈ steps Z) :
    s ∈ DyadicRosserSchedule.schedule ScoredSieve.noClip Z :=
  (List.mem_filter.mp h).1

private theorem below_cutoff {Z : ℕ} {s : SieveStep} (h : s ∈ steps Z) :
    (s.prime:ℝ) < boundary Z :=
  of_decide_eq_true (List.mem_filter.mp h).2

private theorem step_prime {Z : ℕ} {s : SieveStep} (h : s ∈ steps Z) : s.prime.Prime :=
  DyadicRosserSchedule.pr (step_mem h)

private theorem step_pairwise (Z : ℕ) :
    (steps Z).Pairwise (fun a b => b.prime < a.prime ∧ b.score ≤ a.score) := by
  unfold steps ScoredSieve.atThreshold
  have desc := List.pairwise_map.mp (DyadicRosserSchedule.decreasing ScoredSieve.noClip Z)
  have ord := DyadicRosserSchedule.ord ScoredSieve.noClip Z
  exact (desc.and ord).filter _

private theorem step_nodup (Z : ℕ) : ((steps Z).map SieveStep.prime).Nodup :=
  (List.pairwise_map.mpr ((step_pairwise Z).imp (fun h => h.1))).imp (fun h => ne_of_gt h)

theorem squarefree {Z j d : ℕ} (h : d ∈ upperModuli Z j) : Squarefree d := by
  obtain ⟨xs,hxs,rfl⟩ := Rosser.mem_moduli.mp h
  exact (Rosser.upper_modulus ((step_pairwise Z).imp (fun h => h.2)) (step_nodup Z)
    (fun _ => step_prime) (z := boundary Z) (fun _ hs => (below_cutoff hs).le)
    (fun _ hs => DyadicRosserSchedule.scored (step_mem hs)) hxs).1

private theorem step_scored {Z : ℕ} {s : SieveStep} (h : s ∈ steps Z) :
    s.prime^4 ≤ (2:ℕ)^s.score := by
  have h₁ := (DyadicRosserSchedule.label (step_mem h)).2.1
  exact (DyadicRosserSchedule.score_iff (step_prime h).pos).mp h₁.le

/-- The archived last-bit formula covers all upper moduli, including
the unit modulus and levels whose score is not a multiple of four. -/
theorem modulus_limit {Z j d : ℕ} (level : 9 ≤ j) (h : d ∈ upperModuli Z j) :
    d < (2:ℕ)^((j+3)/4-3+1) := by
  let last := (j+3)/4-3
  change d < (2:ℕ)^(last+1)
  by_cases hd : d = 1
  · rw [hd]
    exact one_lt_pow₀ (by decide : 1 < (2:ℕ)) (Nat.succ_ne_zero last)
  have debit := (Rosser.upper_modulus_limit (step_pairwise Z) (fun _ => step_prime)
    (fun _ => step_scored) h hd).1
  have cap : j ≤ 4*(last+3) := by unfold last; omega
  by_contra! hlarge
  have grow := Nat.pow_le_pow_left (Nat.mul_le_mul_left 4 hlarge) 4
  have eq : (4*(2:ℕ)^(last+1))^4 = 2^(4*(last+3)) := by
    calc
      _ = ((2:ℕ)^(last+3))^4 := by
        congr 1
        rw [show (4:ℕ)=2^2 by decide,←pow_add]
        congr 1
        omega
      _ = _ := by rw [←pow_mul,Nat.mul_comm (last+3)]
  rw [eq] at grow
  exact (not_le_of_gt debit) ((Nat.pow_le_pow_right (by decide) cap).trans grow)

private theorem boundary_pow (Z : ℕ) : boundary Z^4 = (2:ℝ)^Z := by
  unfold boundary
  rw [← Real.rpow_mul_natCast (by norm_num)]
  rw [show (Z:ℝ)/4*(4:ℕ)=(Z:ℕ) by norm_num,Real.rpow_natCast]

theorem covers (Z j : ℕ) : CoversRough (upperModuli Z j) (boundary Z) := by
  intro m
  have sum :
      (Rosser.evaluate (Rosser.dividesIndicator m) (steps Z)).upper j =
        ∑ d ∈ upperModuli Z j, if d∣m then sieveSign d else 0 := by
    have expansion := BrunMarkedUpstream.evaluate_indicator (steps Z) j m
      (fun _ => step_prime) (step_nodup Z)
    rw [expansion]
    apply sum_congr rfl
    intro d hd
    rw [← BrunMarkedUpstream.sign_eq (squarefree hd)]
    split <;> simp
  rw [←sum]
  have same : SieveMass.Rough (boundary Z) m ↔ ∀ s ∈ steps Z, ¬s.prime∣m := by
    constructor
    · intro hr s hs div
      exact ((hr s.prime (step_prime hs) div).not_gt) (below_cutoff hs)
    · intro hr p pr div
      apply le_of_not_gt
      intro low
      have mem := (ScoredSieve.threshold_mem (p := p) (boundary_pow Z).le).mpr ⟨pr,low⟩
      change p ∈ (steps Z).map SieveStep.prime at mem
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp mem
      exact hr s hs div
  simp only [same]
  exact (Rosser.pointwise_brackets (steps Z) m j).2

private theorem reciprocal_eq (Z j : ℕ) :
    reciprocal Z j = ∑ d ∈ upperModuli Z j, sieveSign d/(d:ℝ) := by
  unfold reciprocal
  rw [DyadicBlockMachine.upper_model (steps Z) (fun _ => step_prime) (step_nodup Z)]
  apply sum_congr rfl
  intro d hd
  rw [BrunMarkedUpstream.sign_eq (squarefree hd),div_eq_mul_inv]

private theorem weighted_upper (n A Z j : ℕ) (P : Finset ℕ) (w : ℕ → ℝ)
    (nonneg : ∀ p ∈ P, 0 ≤ w p) :
    (∑ p ∈ P, w p*SieveMass.cofactorMass n A p (boundary Z)) ≤
      (halfRadius n:ℝ)*reciprocal Z j*(∑ p ∈ P, w p/(p:ℝ)) +
      halfTentRectangle n A (upperModuli Z j) P sieveSign w := by
  apply (sum_le_sum (fun p hp => mul_le_mul_of_nonneg_left
    (BrunMarkedAdapter.cofactor_upper n A p (covers Z j)) (nonneg p hp))).trans_eq
  rw [reciprocal_eq]
  unfold BrunMarkedAdapter.upperCofactor halfTentRectangle
  simp only [mul_sum,Finset.sum_mul]
  rw [sum_comm]
  conv_rhs => enter [1]; rw [sum_comm]
  simp only [BrunMarkedAdapter.divisorMass,halfTentDivisorDiscrepancy,SieveMass.halfInterval]
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro d _
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro p _
  push_cast
  ring

private theorem word_add (u v : ℕ) : value (u+v) = value u+value v := by
  simp [value,add_div]

private theorem word_unit : value unit = 1 := by norm_num [value]

/-- One actual marked block, using the original directed harmonic word
and a certified spatial word for exactly the same Rosser polynomial. -/
theorem block_of_words (theta : Theta4) {n A Z Y lo hi j e spatial : ℕ}
    (ordered : lo < hi) (span : hi ≤ lo+16) (logMin : 26 ≤ 69*lo/1600)
    (cutoff : hi ≤ 4*Y)
    (model : reciprocal Z j ≤ BlockSieve.V (quarterPrefix Z)*(1+value e))
    (rect : |halfTentRectangle n A (upperModuli Z j) (FinePrimeMass.block lo hi)
        sieveSign (weight Y)| ≤ value spatial*halfTableVolume n Z) :
    (unit:ℝ)*(∑ p ∈ FinePrimeMass.block lo hi, max 0 ((Y:ℝ)-score p)*
      SieveMass.cofactorMass n A p (boundary Z)) ≤
        ((harmonicWord Y lo hi e+spatial:ℕ):ℝ)*Y*halfTableVolume n Z := by
  let P := FinePrimeMass.block lo hi
  let W := halfTableVolume n Z
  let m := ∑ p ∈ P, weight Y p/(p:ℝ)
  let gross := ∑ p ∈ P, weight Y p*SieveMass.cofactorMass n A p (boundary Z)
  have hp : 16 < lo := by omega
  have ypos : 0 < (Y:ℝ) := by exact_mod_cast (show 0 < Y by omega)
  have upos : 0 < (unit:ℝ) := by positivity
  have upper {p : ℕ} (h : p ∈ P) : score p ≤ (Y:ℝ) := by
    have bound := FineD9.block_score hp ordered.le h
    have hiy : (hi:ℝ) ≤ 4*(Y:ℝ) := by exact_mod_cast cutoff
    linarith only [bound,hiy]
  have weight_nn (p : ℕ) : 0 ≤ weight Y p := by unfold weight; positivity
  have mn : 0 ≤ m := sum_nonneg (fun p _ => div_nonneg (weight_nn p) (Nat.cast_nonneg p))
  have wn : 0 ≤ W := by
    unfold W halfTableVolume
    exact mul_nonneg (Nat.cast_nonneg _) (BlockSieve.V_pos
      (fun _ hp' => (HalfTable.mem_quarterPrefix.mp hp').1)).le
  have mass := FinePrimeMass.rounded_mark_block_score theta (Q := unit)
    (Y := Y) (by decide) ordered span logMin cutoff
  have mprice : m ≤ value (FinePrimeMass.weightedUpper unit lo hi (4*Y)) := by
    unfold value
    apply (le_div_iff₀ upos).mpr
    rw [mul_comm]
    convert mass using 1
    apply congrArg (fun x : ℝ => (unit:ℝ)*x)
    apply sum_congr rfl
    intro p h
    rw [weight,max_eq_right (sub_nonneg.mpr (upper h)),sub_div,div_self ypos.ne']
  have harm : m*(1+value e) ≤ value (harmonicWord Y lo hi e) := by
    rw [harmonicWord]
    have f : (1+value e) = value (unit+e) := by rw [word_add,word_unit]
    rw [f]
    exact (mul_le_mul_of_nonneg_right mprice (by unfold value; positivity)).trans
      (productWord_sound _ _)
  have raw := weighted_upper n A Z j P (weight Y) (fun p _ => weight_nn p)
  have d₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left model
    (Nat.cast_nonneg (halfRadius n))) mn
  have d₂ := mul_le_mul_of_nonneg_left harm wn
  have d₃ := (le_abs_self _).trans rect
  have money : gross ≤ W*(value (harmonicWord Y lo hi e) + value spatial) := by
    change gross ≤ (halfRadius n:ℝ)*reciprocal Z j*m + _ at raw
    have eq : (halfRadius n:ℝ)*(BlockSieve.V (quarterPrefix Z)*(1+value e))*m =
        W*(m*(1+value e)) := by unfold W halfTableVolume; ring
    rw [eq] at d₁
    linarith only [raw,d₁,d₂,d₃]
  have amount :
      (∑ p ∈ P, max 0 ((Y:ℝ)-score p)*SieveMass.cofactorMass n A p (boundary Z)) =
        (Y:ℝ)*gross := by
    unfold gross
    rw [mul_sum]
    apply sum_congr rfl
    intro p _
    unfold weight
    field_simp [ypos.ne']
  rw [amount,← mul_assoc]
  refine (mul_le_mul_of_nonneg_left money (by positivity : 0 ≤ (unit:ℝ)*Y)).trans_eq ?_
  rw [←word_add]
  unfold value
  change _ = ((harmonicWord Y lo hi e+spatial:ℕ):ℝ)*Y*W
  field_simp [upos.ne']

end

end OppermannP2.HighMarkedRosser
