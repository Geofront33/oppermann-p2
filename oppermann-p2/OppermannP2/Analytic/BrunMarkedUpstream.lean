import OppermannP2.Analytic.BrunMarkedAdapter
import LegendreP2.RosserModulusLimit
import LegendreP2.ScoredSievePartial
import LegendreP2.DyadicMarkedExpansion

/-!
The selected marked row instantiated with the checked Rosser polynomial
from the sibling Legendre workspace. Check this bridge with:

    lake env zsh -c 'LEAN_PATH="$PWD/../legendre-p2/lean/.lake/build/lib/lean:$LEAN_PATH" lean OppermannP2/Analytic/BrunMarkedUpstream.lean'
-/

namespace OppermannP2.BrunMarkedUpstream

open Finset SievePointwise BrunBudget BrunMarkedAdapter
open LegendreP2 Rosser DyadicPrimeMass
open scoped ArithmeticFunction.Moebius Classical

noncomputable section

private abbrev z : ℝ := boundary 742

private opaque selection :
    {ss : List SieveStep // ss = ScoredSieve.atThreshold 742 z} := ⟨_,rfl⟩

/-- Each prime strictly below the actual ordinary cutoff is selected
once, in descending order with its ceiling quarter-bit score. -/
def retainedSteps : List SieveStep := selection.1

theorem retainedSteps_eq : retainedSteps = ScoredSieve.atThreshold 742 z := selection.2

/-- Actual moduli in the chosen upper Rosser polynomial. -/
def retainedModuli : Finset ℕ := Rosser.moduli retainedSteps true rowLevel

private theorem cutoff_pow : z^4 = (2:ℝ)^(742:ℕ) := by
  change (((2:ℝ)^((742:ℝ)/4))^4) = _
  rw [← Real.rpow_mul_natCast (by norm_num)]
  rw [show (742:ℝ)/4*(4:ℕ)=(742:ℕ) by norm_num,Real.rpow_natCast]

private theorem mem_schedule {s : SieveStep} (hs : s∈retainedSteps) :
    s∈DyadicRosserSchedule.schedule ScoredSieve.noClip 742 := by
  rw [retainedSteps_eq] at hs
  exact (List.mem_filter.mp hs).1

private theorem below_cutoff {s : SieveStep} (hs : s∈retainedSteps) : (s.prime:ℝ)<z := by
  rw [retainedSteps_eq] at hs
  exact of_decide_eq_true (List.mem_filter.mp hs).2

private theorem prime {s : SieveStep} (hs : s∈retainedSteps) : s.prime.Prime :=
  DyadicRosserSchedule.pr (mem_schedule hs)

private theorem scored {s : SieveStep} (hs : s∈retainedSteps) :
    s.prime^4≤(2:ℕ)^s.score := by
  have h := (DyadicRosserSchedule.label (mem_schedule hs)).2.1
  exact (DyadicRosserSchedule.score_iff (prime hs).pos).mp h.le

private theorem schedule_pairwise :
    retainedSteps.Pairwise (fun a b=>b.prime<a.prime ∧ b.score≤a.score) := by
  rw [retainedSteps_eq]
  have desc := List.pairwise_map.mp (DyadicRosserSchedule.decreasing ScoredSieve.noClip 742)
  have ordered := DyadicRosserSchedule.ord ScoredSieve.noClip 742
  exact (desc.and ordered).filter _

private theorem schedule_nodup : (retainedSteps.map SieveStep.prime).Nodup :=
  (List.pairwise_map.mpr (schedule_pairwise.imp (fun h ↦ h.1))).imp
    (fun h ↦ ne_of_gt h)

private theorem sqf_of_mem {d : ℕ} (h : d∈retainedModuli) : Squarefree d := by
  obtain ⟨xs,hxs,rfl⟩ := Rosser.mem_moduli.mp h
  exact (Rosser.upper_modulus
    (schedule_pairwise.imp (fun h ↦ h.2)) schedule_nodup (fun _ ↦ prime)
    (z:=z) (fun _ hs ↦ (below_cutoff hs).le)
    (fun _ hs ↦ DyadicRosserSchedule.scored (mem_schedule hs)) hxs).1

private theorem sign_eq {d : ℕ} (sf : Squarefree d) : sieveSign d = modulusSign d := by
  have count : ArithmeticFunction.cardFactors d = d.primeFactors.card := by
    rw [ArithmeticFunction.cardFactors_apply, ← Nat.toFinset_factors,
      List.toFinset_card_of_nodup sf.nodup_primeFactorsList]
  rw [sieveSign,ArithmeticFunction.moebius_apply_of_squarefree sf,count,
    Int.cast_pow,Int.cast_neg,Int.cast_one,modulusSign]

-- The divisibility-product argument is adapted from the checked
-- LegendreP2.DyadicMarkedRectangle.upper_raw proof.
private theorem signed_indicator (xs : List ℕ) (m : ℕ)
    (pr : ∀p∈xs,p.Prime) (nd : xs.Nodup) :
    Rosser.value (fun p=>if p∣m then 1 else 0) xs =
      (if xs.prod∣m then (-1:ℝ)^xs.length else 0) := by
  induction xs with
  | nil => simp [Rosser.value]
  | cons p ps ih =>
    have pp := pr p List.mem_cons_self
    have tail (q : ℕ) (hq : q∈ps) := pr q (List.mem_cons_of_mem _ hq)
    obtain ⟨fresh,distinct⟩ := List.nodup_cons.mp nd
    have cp : p.Coprime ps.prod := by
      rw [Nat.Prime.coprime_iff_not_dvd pp]
      intro dvd
      obtain ⟨q,hq,pq⟩ := pp.prime.dvd_prod_iff.mp dvd
      exact fresh (((Nat.prime_dvd_prime_iff_eq pp (tail q hq)).mp pq).symm ▸ hq)
    have divides : p*ps.prod∣m ↔ p∣m ∧ ps.prod∣m :=
      ⟨fun h ↦ ⟨(dvd_mul_right p ps.prod).trans h,(dvd_mul_left ps.prod p).trans h⟩,
        fun h ↦ cp.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
    have htail := ih tail distinct
    unfold Rosser.value at htail ⊢
    simp only [List.map_cons,List.prod_cons,List.length_cons,htail,divides,pow_succ]
    by_cases a : p∣m <;> by_cases b : ps.prod∣m <;> simp [a,b,mul_comm]

private theorem evaluate_indicator (ss : List SieveStep) (j m : ℕ)
    (pr : ∀s∈ss,s.prime.Prime) (nd : (ss.map SieveStep.prime).Nodup) :
    (Rosser.evaluate (Rosser.dividesIndicator m) ss).upper j =
      ∑d∈moduli ss true j, modulusSign d * (if d∣m then 1 else 0) := by
  calc
    _ = ((monomials ss true j).map
        (Rosser.value (fun p=>if p∣m then 1 else 0))).sum := by
        rw [show Rosser.dividesIndicator m = (fun s : SieveStep => if s.prime∣m then 1 else 0) by
          funext s
          by_cases h : s.prime∣m <;> simp [Rosser.dividesIndicator,h]]
        simpa only [ite_true] using
          Rosser.evaluate_monomials (fun p=>if p∣m then 1 else 0) ss true j
    _ = ((monomials ss true j).map
        (fun xs=> (-1:ℝ)^xs.length * (if xs.prod∣m then 1 else 0))).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro xs h
      have sub := Rosser.monomial_sublist h
      rw [signed_indicator xs m (fun p hp ↦ by
        obtain ⟨s,hs,rfl⟩ := List.mem_map.mp (sub.subset hp)
        exact pr s hs) (nd.sublist sub)]
      split <;> simp
    _ = _ := (Rosser.sum_moduli ss pr nd true j (fun d ↦ if d∣m then 1 else 0)).symm

private theorem sum_indicator (m : ℕ) :
    (Rosser.evaluate (Rosser.dividesIndicator m) retainedSteps).upper rowLevel =
      ∑ d ∈ retainedModuli, if d∣m then sieveSign d else 0 := by
  rw [evaluate_indicator _ _ _ (fun _ ↦ prime) schedule_nodup]
  apply sum_congr rfl
  intro d hd
  rw [← sign_eq (sqf_of_mem hd)]
  split <;> simp

theorem coversRough : CoversRough retainedModuli z := by
  intro m
  rw [←sum_indicator]
  have equivalent : SieveMass.Rough z m ↔ ∀ s∈retainedSteps, ¬s.prime∣m := by
    constructor
    · intro rough s hs div
      exact ((rough s.prime (prime hs) div).not_gt) (below_cutoff hs)
    · intro rough p pr div
      apply le_of_not_gt
      intro low
      have mem := (ScoredSieve.threshold_mem (p:=p) cutoff_pow.le).mpr ⟨pr,low⟩
      rw [←retainedSteps_eq] at mem
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp mem
      exact rough s hs div
  simp only [equivalent]
  exact (Rosser.pointwise_brackets retainedSteps m rowLevel).2

/-- The finite reciprocal model is the pointwise Rosser polynomial
evaluated at the actual prime reciprocals. -/
theorem model_eq (n A : ℕ) :
    rowModel n A retainedModuli = (halfRadius n:ℝ) *
      (Rosser.evaluate (fun s=>(s.prime:ℝ)⁻¹) retainedSteps).upper rowLevel *
      ∑ p ∈ rowPrimes n A, rowMark p/(p:ℝ) := by
  unfold rowModel
  rw [DyadicBlockMachine.upper_model retainedSteps (fun _ ↦ prime) schedule_nodup]
  congr 2
  apply sum_congr rfl
  intro d hd
  rw [sign_eq (sqf_of_mem hd),div_eq_mul_inv]

/-- The integer-window cofactor mass in the archived marked cell is
bounded by the actual Rosser model plus the checked normalized error.
Theta4 supplies the prime-density and sieve-volume estimates. -/
theorem marked_row_le_rosser_add_error {n A : ℕ} (theta : Theta4) (hn : 1999 ≤ n)
    (hA : A=n^2 ∨ A=n*(n+1)) (scoreLower : (2:ℕ)^7348 ≤ (n^2+2*n)^4) :
    (∑ p ∈ rowPrimes n A, rowMark p * SieveMass.cofactorMass n A p z) ≤
      ((halfRadius n:ℝ) *
        (Rosser.evaluate (fun s=>(s.prime:ℝ)⁻¹) retainedSteps).upper rowLevel) *
        (∑ p ∈ rowPrimes n A, rowMark p/(p:ℝ)) + BrunBudget.value 16827125 * rowVolume n := by
  rw [←model_eq]
  exact marked_row_le_model_add_error theta hn hA scoreLower retainedModuli
    (fun _ ↦ sqf_of_mem)
    (fun _ hd hne ↦ (Rosser.upper_modulus_limit schedule_pairwise (fun _ ↦ prime)
        (fun _ ↦ scored) hd hne).1)
    coversRough

end

end OppermannP2.BrunMarkedUpstream
