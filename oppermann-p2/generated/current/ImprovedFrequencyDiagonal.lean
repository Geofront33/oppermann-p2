import OppermannP2.Analytic.HeadTail.PrefixFrequencyDiagonal
import Mathlib.Data.Finset.Max
import Batteries.Tactic.OpenPrivate

/-! A shorter odd-box collision bound for the rectangular Fourier kernel. -/

namespace OppermannP2.ImprovedFrequencyDiagonal

open Finset
open PrefixFrequencyDiagonal (odds mem_odds)
open scoped BigOperators
open private odd_harmonic matching_pairs_cast from OppermannP2.Analytic.HeadTail.PrefixFrequencyDiagonal

private theorem odd_sub_dvd {a b d : ℕ} (ao : Odd a) (bo : Odd b)
    (ad : d ∣ a) (bd : d ∣ b) : 2*d ∣ a-b := by
  obtain ⟨u, hu⟩ := ad
  obtain ⟨v, hv⟩ := bd
  rw [hu] at ao
  rw [hv] at bo
  obtain ⟨i, hi⟩ := (Nat.odd_mul.mp ao).2
  obtain ⟨j, hj⟩ := (Nat.odd_mul.mp bo).2
  have sub : u-v = 2*(i-j) := by omega
  refine ⟨i-j, ?_⟩
  rw [hu,hv,← Nat.mul_sub_left_distrib,sub]
  ac_rfl

/-- An interval of integer length N contains at most
`(N-1)/(2*d)+1` odd multiples of d. -/
theorem odd_box_multiples (S : Finset ℕ) {N d : ℕ}
    (short : ∀ a ∈ S, N ≤ a ∧ a < 2*N ∧ Odd a) :
    (S.filter (fun a => d ∣ a)).card ≤ (N-1)/(2*d)+1 := by
  classical
  let C := S.filter (fun a => d ∣ a)
  change C.card ≤ _
  by_cases nonempty : C.Nonempty
  · let m := C.min' nonempty
    have mC : m ∈ C := C.min'_mem nonempty
    have mbox := short m (mem_filter.mp mC).1
    have divides (a : ℕ) (ha : a ∈ C) : 2*d ∣ a-m :=
      odd_sub_dvd (short a (mem_filter.mp ha).1).2.2 mbox.2.2
        (mem_filter.mp ha).2 (mem_filter.mp mC).2
    have lower (a : ℕ) (ha : a ∈ C) : m ≤ a := C.min'_le a ha
    have hc := card_le_card_of_injOn (s := C) (t := range ((N-1)/(2*d)+1))
      (fun a => (a-m)/(2*d))
      (fun a ha => by
        have abox := short a (mem_filter.mp ha).1
        have diff : a-m ≤ N-1 := by omega
        exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right diff)))
      (fun a ha b hb eq => by
        change (a-m)/(2*d) = (b-m)/(2*d) at eq
        have same := congrArg (fun x : ℕ => x*(2*d)) eq
        rw [Nat.div_mul_cancel (divides a ha),Nat.div_mul_cancel (divides b hb)] at same
        have al := lower a ha
        have bl := lower b hb
        omega)
    simpa only [card_range] using hc
  · rw [not_nonempty_iff_eq_empty.mp nonempty,card_empty]
    exact Nat.zero_le _

private theorem odd_box_card (S : Finset ℕ) {N : ℕ} (np : 0 < N)
    (short : ∀ a ∈ S, N ≤ a ∧ a < 2*N ∧ Odd a) :
    (S.card : ℝ) ≤ ((N:ℝ)+1)/2 := by
  have bound := odd_box_multiples S (d := 1) short
  simp at bound
  have twice : 2 * S.card ≤ N+1 := by omega
  have twiceR : 2 * (S.card : ℝ) ≤ (N:ℝ)+1 := by exact_mod_cast twice
  linarith

private theorem gcd_lt_box_width {N a b : ℕ}
    (al : N ≤ a) (au : a < 2*N) (bl : N ≤ b) (bu : b < 2*N) (diff : a ≠ b) :
    a.gcd b < N := by
  rcases lt_or_gt_of_ne diff with l|r
  · exact (Nat.le_of_dvd (Nat.sub_pos_of_lt l)
      (Nat.dvd_sub (Nat.gcd_dvd_right a b) (Nat.gcd_dvd_left a b))).trans_lt (by omega)
  · exact (Nat.le_of_dvd (Nat.sub_pos_of_lt r)
      (Nat.dvd_sub (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b))).trans_lt (by omega)

private theorem distinct_multiple_charge (S : Finset ℕ) {N d : ℕ}
    (dp : 0 < d)
    (short : ∀ a ∈ S, N ≤ a ∧ a < 2*N ∧ Odd a) :
    (∑ ab ∈ S.offDiag, if d ∣ ab.1 ∧ d ∣ ab.2 then (d:ℝ) else 0) ≤
      (N:ℝ)^2/4*(1/(d:ℝ))+(N:ℝ)/2 := by
  classical
  let C := S.filter (fun a => d ∣ a)
  have equality : S.offDiag.filter (fun ab => d ∣ ab.1 ∧ d ∣ ab.2) = C.offDiag := by
    ext ab
    simp only [mem_filter,mem_offDiag,C]
    tauto
  rw [← sum_filter,equality,sum_const,nsmul_eq_mul]
  by_cases empty : C.card = 0
  · simp only [offDiag_card,empty,Nat.sub_zero,Nat.cast_zero,zero_mul]
    positivity
  have c1 : (1:ℝ) ≤ C.card := by exact_mod_cast (Nat.pos_of_ne_zero empty)
  have dr : (0:ℝ) < d := by exact_mod_cast dp
  have width := odd_box_multiples (d := d) S short
  have cast_width : (C.card:ℝ) ≤ (↑((N-1)/(2*d)) : ℝ)+1 := by exact_mod_cast width
  have scaled : (↑((N-1)/(2*d)) : ℝ) ≤ (N:ℝ)/(2*d) := by
    apply (le_div_iff₀ (by positivity : (0:ℝ) < 2*d)).mpr
    exact_mod_cast (Nat.div_mul_le_self (N-1) (2*d)).trans (Nat.sub_le N 1)
  have ccap : (C.card:ℝ) ≤ (N:ℝ)/(2*d)+1 := by linarith
  have cc : C.card ≤ C.card*C.card := Nat.le_mul_self _
  rw [offDiag_card,Nat.cast_sub cc,Nat.cast_mul]
  have p : (C.card:ℝ)*((C.card:ℝ)-1) ≤ ((N:ℝ)/(2*d)+1)*((N:ℝ)/(2*d)) :=
    mul_le_mul ccap (by linarith) (by linarith) (by positivity)
  calc
    _ = ((C.card:ℝ)*((C.card:ℝ)-1))*(d:ℝ) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right p dr.le).trans_eq (by field_simp; ring)

theorem odd_box_offDiag_gcd (S : Finset ℕ) {N : ℕ} (np : 0 < N)
    (short : ∀ a ∈ S, N ≤ a ∧ a < 2*N ∧ Odd a) :
    (∑ ab ∈ S.offDiag, (ab.1.gcd ab.2:ℝ)) ≤
      (N:ℝ)^2/4*(1+Real.log N/2)+(N:ℝ)*(N+1)/4 := by
  classical
  let D := odds ((N+1)/2)
  let fee (d : ℕ) (ab : ℕ×ℕ) : ℝ := if d ∣ ab.1 ∧ d ∣ ab.2 then (d:ℝ) else 0
  have gcd_in (ab : ℕ×ℕ) (hab : ab ∈ S.offDiag) : ab.1.gcd ab.2 ∈ D := by
    obtain ⟨aS,bS,diff⟩ := mem_offDiag.mp hab
    obtain ⟨al,au,ao⟩ := short ab.1 aS
    obtain ⟨bl,bu,_⟩ := short ab.2 bS
    rw [← Nat.div_mul_cancel (Nat.gcd_dvd_left ab.1 ab.2)] at ao
    have bound := gcd_lt_box_width al au bl bu diff
    exact mem_odds.mpr ⟨by omega, (Nat.odd_mul.mp ao).2⟩
  have d_card : (D.card:ℝ) ≤ ((N:ℝ)+1)/2 := by
    have exact_card : D.card = (N+1)/2 := by simp [D,odds]
    have cast_card : 2 * (D.card:ℝ) ≤ (N:ℝ)+1 := by
      exact_mod_cast (show 2*D.card ≤ N+1 by rw [exact_card]; omega)
    linarith
  have harmonic : (∑ d ∈ D, (1:ℝ)/d) ≤ 1+Real.log N/2 := by
    apply (odd_harmonic (N := (N+1)/2) (by omega)).trans
    have lower : (0:ℝ) < ↑((N+1)/2) := by exact_mod_cast (show 0 < (N+1)/2 by omega)
    have upper : (↑((N+1)/2):ℝ) ≤ N := by exact_mod_cast (show (N+1)/2 ≤ N by omega)
    linarith only [Real.log_le_log lower upper]
  calc
    _ ≤ ∑ ab ∈ S.offDiag, ∑ d ∈ D, fee d ab := by
      apply sum_le_sum
      intro ab hab
      have face := single_le_sum (f := fun d => fee d ab)
        (fun d _ => by unfold fee; split <;> positivity) (gcd_in ab hab)
      simpa [fee,Nat.gcd_dvd_left,Nat.gcd_dvd_right] using face
    _ = ∑ d ∈ D, ∑ ab ∈ S.offDiag, fee d ab := sum_comm
    _ ≤ ∑ d ∈ D, ((N:ℝ)^2/4*(1/(d:ℝ))+(N:ℝ)/2) := by
      apply sum_le_sum
      intro d hd
      have dp : 0 < d := by
        obtain ⟨j,hj⟩ := (mem_odds.mp hd).2
        omega
      exact distinct_multiple_charge S dp short
    _ = (N:ℝ)^2/4*(∑ d ∈ D, (1:ℝ)/d)+(D.card:ℝ)*((N:ℝ)/2) := by
      rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left harmonic (by positivity : 0 ≤ (N:ℝ)^2/4)
      have c := mul_le_mul_of_nonneg_right d_card (by positivity : (0:ℝ) ≤ N/2)
      linarith only [h,c]

#print axioms odd_box_offDiag_gcd

/-- For odd denominators in one dyadic box and a positive frequency block
with at most K members below 2K, the collision count is at most one quarter
of the former rectangular bound. -/
theorem box_matches_quarter (S F : Finset ℕ) {N K : ℕ} (np : 0 < N)
    (short : ∀ a ∈ S, N ≤ a ∧ a < 2*N ∧ Odd a)
    (positive : ∀ k ∈ F, 0 < k) (bounded : ∀ k ∈ F, k < 2*K) (card : F.card ≤ K) :
    (↑((((S ×ˢ F) ×ˢ (S ×ˢ F)).filter
      (fun p => p.1.2 * p.2.1 = p.2.2 * p.1.1)).card) : ℝ) ≤
      (K : ℝ) * N * (8 + Real.log N) / 4 := by
  classical
  let count (ab : ℕ×ℕ) := ((F ×ˢ F).filter (fun kl => kl.1 * ab.2 = kl.2 * ab.1)).card
  have equality : (((S ×ˢ F) ×ˢ (S ×ˢ F)).filter
      (fun p => p.1.2 * p.2.1 = p.2.2 * p.1.1)).card = ∑ ab ∈ S ×ˢ S, count ab := by
    simp_rw [count,card_eq_sum_ones,sum_filter,sum_product]
    apply sum_congr rfl
    intro a _
    exact sum_comm
  have eq_card (ab : ℕ×ℕ) (hab : ab ∈ S.diag) : count ab ≤ K := by
    obtain ⟨ha,same⟩ := mem_diag.mp hab
    have ap := np.trans_le (short _ ha).1
    have bound := card_le_card_of_injOn
      (s := (F ×ˢ F).filter (fun kl => kl.1 * ab.2 = kl.2 * ab.1)) (t := F) Prod.fst
      (fun kl hk => (mem_product.mp (mem_filter.mp hk).1).1)
      (fun kl hk xy hx eq => by
        have hkl := (mem_filter.mp hk).2
        have hxy := (mem_filter.mp hx).2
        rw [← same] at hkl hxy
        exact Prod.ext eq ((Nat.mul_right_cancel ap hkl).symm.trans
          (eq.trans (Nat.mul_right_cancel ap hxy))))
    exact bound.trans card
  have split : (∑ ab ∈ S.diag, (count ab:ℝ))+(∑ ab ∈ S.offDiag, (count ab:ℝ)) =
      ∑ ab ∈ S ×ˢ S, (count ab:ℝ) := by
    have di := S.diag_eq_filter
    have off : S.offDiag = (S ×ˢ S).filter (fun ab => ¬ ab.1 = ab.2) := by
      ext ab
      simp only [mem_filter,mem_product,mem_offDiag]
      tauto
    rw [di,off]
    exact sum_filter_add_sum_filter_not (S ×ˢ S) (fun ab => ab.1 = ab.2) _
  have main : (∑ ab ∈ S.diag, (count ab:ℝ)) ≤ (S.card:ℝ)*K := by
    calc
      _ ≤ ∑ _ab ∈ S.diag, (K:ℝ) := sum_le_sum fun ab hab => by exact_mod_cast eq_card ab hab
      _ = _ := by rw [sum_const,nsmul_eq_mul,diag_card]
  have nr : (0:ℝ) < N := by exact_mod_cast np
  have kr : (0:ℝ) ≤ K := Nat.cast_nonneg K
  have off : (∑ ab ∈ S.offDiag, (count ab:ℝ)) ≤
      ((2:ℝ)*K/N)*((N:ℝ)^2/4*(1+Real.log N/2)+(N:ℝ)*(N+1)/4) := by
    calc
      _ ≤ ∑ ab ∈ S.offDiag, ((2:ℝ)*K/N)*(ab.1.gcd ab.2:ℝ) := by
        apply sum_le_sum
        intro ab hab
        have aN := (short _ (mem_offDiag.mp hab).1).1
        have ar : (N:ℝ) ≤ ab.1 := by exact_mod_cast aN
        have cap := matching_pairs_cast (a := ab.1) (b := ab.2) (T := 2*K) F
          (np.trans_le aN) positive (fun k hk => (bounded k hk).le)
        have scale := div_le_div_of_nonneg_left (show 0 ≤ (2:ℝ)*K by positivity) nr ar
        exact cap.trans (by
          push_cast
          exact mul_le_mul_of_nonneg_right scale (Nat.cast_nonneg _))
      _ = ((2:ℝ)*K/N)*∑ ab ∈ S.offDiag, (ab.1.gcd ab.2:ℝ) := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (odd_box_offDiag_gcd S np short) (by positivity)
  rw [equality,Nat.cast_sum,← split]
  by_cases nOne : N = 1
  · subst N
    have empty : S.offDiag = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro ab hab
      obtain ⟨aS,bS,ne⟩ := mem_offDiag.mp hab
      have a := short _ aS
      have b := short _ bS
      omega
    have card_cap := odd_box_card S (by decide) short
    have le := mul_le_mul_of_nonneg_right card_cap kr
    simp [empty]
    norm_num at main le ⊢
    linarith only [main,le]
  · have large : (2:ℝ) ≤ N := by exact_mod_cast (show 2 ≤ N by omega)
    have diag := main.trans (mul_le_mul_of_nonneg_right (odd_box_card S np short) kr)
    have all := add_le_add diag off
    have expand : ((N:ℝ)+1)/2*K + (2*K/N)*((N:ℝ)^2/4*(1+Real.log N/2)+(N:ℝ)*(N+1)/4)
        = K*(3*(N:ℝ)/2+1+N*Real.log N/4) := by field_simp; ring
    refine all.trans ?_
    rw [expand]
    calc
      _ ≤ K*(2*(N:ℝ)+N*Real.log N/4) := mul_le_mul_of_nonneg_left (by linarith) kr
      _ = _ := by ring

#print axioms box_matches_quarter

#print axioms odd_box_multiples

end OppermannP2.ImprovedFrequencyDiagonal
