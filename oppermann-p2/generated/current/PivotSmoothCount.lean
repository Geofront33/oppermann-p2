import SmoothReciprocalEnergy
import Batteries.Tactic.OpenPrivate

/-! A dyadic smooth-count profile with real quotient-box endpoints.
The normalized count and reciprocal energy have the same prime-removal weights. -/

namespace OppermannP2.PivotSmoothCount

open Finset Real SmoothReciprocalEnergy
open ScoreSieveCoprime (dividedAxis)
open private supported_quotient from SmoothReciprocalEnergy
open scoped Classical

noncomputable section

def count (A : Finset ℕ) (M : ℝ) : ℝ := (A.card : ℝ)/M

theorem odd_card_bound {A : Finset ℕ} {M : ℝ} (mp : 0 < M)
    (support : ∀ a ∈ A, M ≤ (a:ℝ) ∧ (a:ℝ) < 2*M ∧ Odd a) :
    (A.card : ℝ) ≤ M/2+1 ∧ (1 ≤ M → (A.card : ℝ) ≤ M) := by
  by_cases empty : A = ∅
  · simp only [empty,card_empty,Nat.cast_zero]
    exact ⟨by linarith,fun lower => by linarith⟩
  have nonempty : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr empty
  let p := A.min' nonempty
  let q := A.max' nonempty
  have hp : p ∈ A := min'_mem _ _
  have hq : q ∈ A := max'_mem _ _
  have pw := support p hp
  have qw := support q hq
  have lo : p ≤ q := min'_le _ _ hq
  have inject : Set.InjOn (fun a : ℕ => a/2) A := by
    intro a ha b hb h
    obtain ⟨x,hx⟩ := (support a ha).2.2
    obtain ⟨y,hy⟩ := (support b hb).2.2
    dsimp only at h
    omega
  have interval : A.image (fun a => a/2) ⊆ Icc (p/2) (q/2) := by
    intro b hb
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
    exact mem_Icc.mpr ⟨Nat.div_le_div_right (min'_le _ _ ha),
      Nat.div_le_div_right (le_max' _ _ ha)⟩
  have length := card_le_card interval
  rw [card_image_of_injOn inject,Nat.card_Icc] at length
  obtain ⟨u,hu⟩ := pw.2.2
  obtain ⟨v,hv⟩ := qw.2.2
  have edges : 2*A.card+p ≤ q+2 := by omega
  have castEdges : 2*(A.card:ℝ)+(p:ℝ) ≤ (q:ℝ)+2 := by exact_mod_cast edges
  have span : 2*((A.card:ℝ)-1) < M := by linarith only [castEdges,pw.1,qw.2.1]
  refine ⟨by linarith only [span],fun m1 => ?_⟩
  by_cases single : A.card ≤ 1
  · exact (show (A.card:ℝ) ≤ 1 by exact_mod_cast single).trans m1
  · have two : (2:ℝ) ≤ A.card := by exact_mod_cast (show 2 ≤ A.card by omega)
    linarith only [two,span]

private theorem removal_bound {A P : Finset ℕ} {M T s : ℝ}
    (mp : 0 < M) (sp : 0 < s) (tp : 1 < T) (lower : s*log T ≤ log M)
    (support : Supported P A M) (primes : ∀ p ∈ P, p.Prime) :
    count A M ≤ (∑ p ∈ P,primeMass T p*count (dividedAxis A p) (M/p))/s := by
  have sums := logarithm_split (A := A) (P := P) (fun _ => 1)
    (fun a ha => (support a ha).2.2.2.1)
    (fun a ha => (support a ha).2.2.2.2) primes
  simp only [mul_one, sum_const, nsmul_eq_mul] at sums
  have start : (A.card:ℝ)*(s*log T) ≤ ∑ a∈A,log a := by
    rw [←nsmul_eq_mul,←sum_const]
    exact sum_le_sum fun a ha => lower.trans (log_le_log mp (support a ha).1)
  have decline : count A M*(s*log T) ≤ (∑ a∈A,log a)/M := by
    unfold count
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right start mp.le
  have lp : 0 < log T := log_pos tp
  have eq : (∑ a∈A,log a)/M =
      (∑ p ∈ P,primeMass T p*count (dividedAxis A p) (M/p))*log T := by
    rw [sums,Finset.sum_div,Finset.sum_mul]
    apply sum_congr rfl
    intro p hp
    unfold primeMass count
    have pp : (p:ℝ) ≠ 0 := by exact_mod_cast (primes p hp).ne_zero
    field_simp [mp.ne',lp.ne',pp]
  apply (le_div_iff₀ sp).mpr
  apply le_of_mul_le_mul_right _ lp
  rw [mul_assoc,←eq]
  exact decline

def BoxCount (P : Finset ℕ) (T : ℝ) (bins j : ℕ) (upper : ℝ) : Prop :=
  ∀ {M : ℝ} {A : Finset ℕ}, 0 < M → (j:ℝ)/bins*log T ≤ log M →
    Supported P A M → count A M ≤ upper

theorem initial_box_count (P : Finset ℕ) (T : ℝ) (tp : 1 < T) (bins j : ℕ) :
    BoxCount P T bins j (min 1 (1/2+exp (-((j:ℝ)/bins*log T)))) := by
  intro M A mp lower support
  have u0 : 0 ≤ (j:ℝ)/bins*log T := mul_nonneg (by positivity) (log_pos tp).le
  have m1 : 1 ≤ M := one_le_exp_iff.mpr (u0.trans lower) |>.trans_eq (exp_log mp)
  have edges := odd_card_bound mp (fun a ha => ⟨(support a ha).1,(support a ha).2.1,(support a ha).2.2.1⟩)
  apply le_min
  · exact (div_le_one mp).mpr (edges.2 m1)
  · have small := (exp_le_exp.mpr (neg_le_neg lower))
    rw [exp_neg,exp_log mp,←one_div] at small
    apply le_trans (div_le_div_of_nonneg_right edges.1 mp.le)
    rw [add_div,div_right_comm,div_self mp.ne',one_div]
    exact add_le_add_right small _

private theorem box_count_step {P : Finset ℕ} {T epsilon : ℝ} {bins j : ℕ}
    (tp : 1 < T) (np : 0 < bins) (large : bins < j)
    (primes : ∀ p ∈ P, p.Prime ∧ (p:ℝ) ≤ T) (tail : PrimeTailBound P T epsilon)
    (profile : ℕ → ℝ) (nn : 0 ≤ profile) (decreases : Antitone profile)
    (previous : ∀ k < j, BoxCount P T bins k (profile k)) :
    BoxCount P T bins j (((∑ i ∈ range bins,profile (j-bins+i))/bins+
      epsilon*profile (j-bins))/((j:ℝ)/bins)) := by
  intro M A mp lower support
  have bp : (0:ℝ) < bins := by exact_mod_cast np
  have lp := log_pos tp
  have term (p : ℕ) (hp : p ∈ P) (i : ℕ) (hi : i < bins)
      (position : (i:ℝ)/bins ≤ 1-log p/log T) :
      count (dividedAxis A p) (M/p) ≤ profile (j-bins+i) := by
    have pp : (0:ℝ) < p := by exact_mod_cast (primes p hp).1.pos
    apply previous (j-bins+i) (by omega) (div_pos mp pp) _
      (supported_quotient (primes p hp).1 support)
    rw [log_div mp.ne' pp.ne']
    have bound := mul_le_mul_of_nonneg_right position lp.le
    rw [show (1-log p/log T)*log T = log T-log p by field_simp] at bound
    rw [Nat.cast_add,Nat.cast_sub (by omega : bins ≤ j)]
    have scale : ((j:ℝ)-bins+i)/bins*log T =
        (j:ℝ)/bins*log T-log T+(i:ℝ)/bins*log T := by field_simp [bp.ne']
    rw [scale]
    linarith only [lower,bound]
  have jp : 0 < j := np.trans large
  have start := removal_bound mp (by positivity : 0 < (j:ℝ)/bins) tp lower support
    (fun p hp => (primes p hp).1)
  exact start.trans (div_le_div_of_nonneg_right
    (quotient_profile_bound tp np primes tail profile nn decreases _ term) (by positivity))

/-- The smooth row suffix count is uniform over all admissible real box
endpoints. The only numerical input is one antitone profile in `log M/log T`. -/
theorem box_count_profile {P : Finset ℕ} {T epsilon : ℝ} {bins : ℕ}
    (tp : 1 < T) (np : 0 < bins) (primes : ∀ p ∈ P, p.Prime ∧ (p:ℝ) ≤ T)
    (tail : PrimeTailBound P T epsilon) (profile : ℕ → ℝ) (nn : 0 ≤ profile)
    (decreases : Antitone profile)
    (initial : ∀ k ≤ bins, min 1 (1/2+exp (-((k:ℝ)/bins*log T))) ≤ profile k)
    (next : ∀ j, bins < j → min (profile (j-1)) (((∑ i ∈ range bins,profile (j-bins+i))/bins+
      epsilon*profile (j-bins))/((j:ℝ)/bins)) ≤ profile j) (j : ℕ) :
    BoxCount P T bins j (profile j) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro M A mp lower support
    by_cases small : j ≤ bins
    · exact (initial_box_count P T tp bins j mp lower support).trans (initial j small)
    · have big := lt_of_not_ge small
      refine (le_min ?_ ?_).trans (next j big)
      · apply ih (j-1) (by omega) mp _ support
        refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ (by positivity)) (log_pos tp).le).trans lower
        exact_mod_cast Nat.sub_le j 1
      · exact box_count_step tp np big primes tail profile nn decreases ih mp lower support

#print axioms box_count_profile

end
end OppermannP2.PivotSmoothCount
