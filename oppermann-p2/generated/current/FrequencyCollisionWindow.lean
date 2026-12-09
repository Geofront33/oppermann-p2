import ImprovedFrequencyDiagonal
import Batteries.Tactic.OpenPrivate

/-! The frequency budget truncates the harmonic sum over common odd
denominators in an equal-frequency covariance. -/

namespace OppermannP2.FrequencyCollisionWindow

open Finset Real
open ImprovedFrequencyDiagonal (box_matches_quarter)
open PrefixFrequencyDiagonal (odds mem_odds reduced_numerator_dvd)
open private odd_sub_dvd odd_box_card distinct_multiple_charge from ImprovedFrequencyDiagonal
open private matching_pairs_cast from OppermannP2.Analytic.HeadTail.PrefixFrequencyDiagonal

private theorem odd_segment_harmonic (a n : ℕ) :
    (∑ j ∈ range (n+1), (1:ℝ)/(2*((a:ℝ)+j)+1)) ≤
      1/(2*(a:ℝ)+1)+(log (2*((a:ℝ)+n)+1)-log (2*(a:ℝ)+1))/2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    let x : ℝ := 2*((a:ℝ)+n)+1
    let y : ℝ := x+2
    have xp : 0 < x := by unfold x; positivity
    have yp : 0 < y := by unfold y; positivity
    have cmp := Real.log_le_sub_one_of_pos (div_pos xp yp)
    rw [log_div xp.ne' yp.ne'] at cmp
    have eq : x/y-1 = -(2/y) := by field_simp; unfold y; ring
    rw [eq] at cmp
    have step : 1/y ≤ (log y-log x)/2 := by
      simp only [div_eq_mul_inv] at cmp ⊢
      linarith only [cmp]
    rw [sum_range_succ]
    push_cast
    have ey : 2*((a:ℝ)+(n+1))+1 = y := by unfold y x; ring
    rw [ey]
    exact (add_le_add ih step).trans_eq (by ring)

private theorem harmonic_between {N K : ℕ} (kp : 0 < K)
    (D : Finset ℕ) (rangeD : ∀ d ∈ D, Odd d ∧ 2*d ≤ N ∧ N ≤ 2*K*d) :
    (∑ d ∈ D, (1:ℝ)/d) ≤ 1 + log (K:ℝ)/2 := by
  classical
  have logK : 0 ≤ log (K:ℝ) := log_nonneg (by exact_mod_cast kp)
  by_cases nonempty : D.Nonempty
  · let m := D.min' nonempty
    let v := D.max' nonempty
    have hm : m ∈ D := min'_mem D nonempty
    have hv : v ∈ D := max'_mem D nonempty
    obtain ⟨a, ma⟩ := (rangeD m hm).1
    obtain ⟨b, vb⟩ := (rangeD v hv).1
    have le : m ≤ v := min'_le D v hv
    have ab : a ≤ b := by omega
    let emb : ℕ ↪ ℕ := ⟨fun j => 2*(a+j)+1, by
      intro j k eq
      change 2*(a+j)+1 = 2*(a+k)+1 at eq
      omega⟩
    have point (j : ℕ) : emb j = 2*(a+j)+1 := rfl
    have contain : D ⊆ (range (b-a+1)).map emb := by
      intro d hd
      obtain ⟨s, ds⟩ := (rangeD d hd).1
      have lower : m ≤ d := min'_le D d hd
      have upper : d ≤ v := le_max' D d hd
      refine mem_map.mpr ⟨s-a, mem_range.mpr (by omega), ?_⟩
      rw [point]
      omega
    have cap : (∑ d ∈ D, (1:ℝ)/d) ≤ ∑ d ∈ (range (b-a+1)).map emb, (1:ℝ)/d :=
      sum_le_sum_of_subset_of_nonneg contain (fun d _ _ => by positivity)
    rw [sum_map] at cap
    have compare := odd_segment_harmonic a (b-a)
    have endpoint : a+(b-a)=b := Nat.add_sub_of_le ab
    have endpointR : (a:ℝ)+((b-a:ℕ):ℝ)=b := by exact_mod_cast endpoint
    have mR : (m:ℝ)=2*(a:ℝ)+1 := by exact_mod_cast ma
    have vR : (v:ℝ)=2*(b:ℝ)+1 := by exact_mod_cast vb
    have mr : (0:ℝ) < m := by rw [mR]; positivity
    have vr : (0:ℝ) < v := by rw [vR]; positivity
    have upperV : (v:ℝ) ≤ K*m := by
      have t : 2*v ≤ 2*K*m := (rangeD v hv).2.1.trans (rangeD m hm).2.2
      have r : (2:ℝ)*v ≤ 2*K*m := by exact_mod_cast t
      linarith only [r]
    have logs : log (v:ℝ)-log (m:ℝ) ≤ log (K:ℝ) := by
      rw [← log_div vr.ne' mr.ne']
      exact log_le_log (by positivity) ((div_le_iff₀ mr).mpr upperV)
    have first : 1/(m:ℝ) ≤ 1 := by
      apply (div_le_iff₀ mr).mpr
      norm_num
      exact_mod_cast (show 1 ≤ m by omega)
    calc
      _ ≤ ∑ j ∈ range (b-a+1), (1:ℝ)/(2*((a:ℝ)+j)+1) := by
        simpa only [point,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] using cap
      _ ≤ _ := compare.trans (by rw [endpointR, ←mR, ←vR]; linarith only [first,logs])
  · rw [not_nonempty_iff_eq_empty.mp nonempty, sum_empty]
    positivity

private theorem odd_gcd_range {N a b : ℕ} (al : N ≤ a) (au : a < 2*N)
    (bl : N ≤ b) (bu : b < 2*N) (ao : Odd a) (bo : Odd b) (sep : a ≠ b) :
    Odd (a.gcd b) ∧ 2*(a.gcd b) ≤ N := by
  have ga := Nat.gcd_dvd_left a b
  have gb := Nat.gcd_dvd_right a b
  have o := (Nat.odd_mul.mp (show Odd (a/(a.gcd b)*a.gcd b) by
    rw [Nat.div_mul_cancel ga]; exact ao)).2
  have cap : 2*(a.gcd b) ≤ N := by
    rcases lt_or_gt_of_ne sep with ab | ba
    · have de := Nat.le_of_dvd (Nat.sub_pos_of_lt ab) (odd_sub_dvd bo ao gb ga)
      omega
    · have de := Nat.le_of_dvd (Nat.sub_pos_of_lt ba) (odd_sub_dvd ao bo ga gb)
      omega
  exact ⟨o,cap⟩

theorem gcd_lower_of_equal_frequency {N K a b k l : ℕ} (ap : 0 < a)
    (al : N ≤ a) (kp : 0 < k) (ku : k < 2*K) (equal : k*b=l*a) :
    N ≤ 2*K*(a.gcd b) := by
  let g := a.gcd b
  have dv : a/g ∣ k := reduced_numerator_dvd ap equal
  have collapse : a/g*g = a := Nat.div_mul_cancel (Nat.gcd_dvd_left a b)
  calc
    N ≤ a := al
    _ = (a/g)*g := collapse.symm
    _ ≤ (2*K)*g := Nat.mul_le_mul_right g ((Nat.le_of_dvd kp dv).trans ku.le)

private theorem gcd_charge_window (S : Finset ℕ) {N K : ℕ} (kp : 0 < K)
    (short : ∀ a ∈ S, N ≤ a ∧ a < 2*N ∧ Odd a) :
    (∑ ab ∈ S.offDiag, if N ≤ 2*K*(ab.1.gcd ab.2) then (ab.1.gcd ab.2:ℝ) else 0) ≤
      (N:ℝ)^2/4*(1+log (K:ℝ)/2)+(N:ℝ)*(N+4)/8 := by
  classical
  let D := (odds ((N+2)/4)).filter fun d => 2*d ≤ N ∧ N ≤ 2*K*d
  let fee (d : ℕ) (ab : ℕ×ℕ) : ℝ := if d ∣ ab.1 ∧ d ∣ ab.2 then (d:ℝ) else 0
  have rangeD : ∀ d ∈ D, Odd d ∧ 2*d ≤ N ∧ N ≤ 2*K*d :=
    fun _ hd => ⟨(mem_odds.mp (mem_filter.mp hd).1).2, (mem_filter.mp hd).2⟩
  have gcd_in (ab : ℕ×ℕ) (hab : ab ∈ S.offDiag)
      (cond : N ≤ 2*K*(ab.1.gcd ab.2)) : ab.1.gcd ab.2 ∈ D := by
    obtain ⟨aS,bS,sep⟩ := mem_offDiag.mp hab
    obtain ⟨al,au,ao⟩ := short _ aS
    obtain ⟨bl,bu,bo⟩ := short _ bS
    obtain ⟨odd,high⟩ := odd_gcd_range al au bl bu ao bo sep
    have ⟨t, ht⟩ := odd
    exact mem_filter.mpr ⟨mem_odds.mpr ⟨by omega,odd⟩,high,cond⟩
  have countD : (D.card:ℝ) ≤ ((N:ℝ)+4)/4 := by
    have cardNat : D.card ≤ (N+2)/4 := by
      exact (card_filter_le _ _).trans_eq (by simp [odds])
    have castNat : (4:ℝ)*D.card ≤ (N:ℝ)+2 := by
      exact_mod_cast (show 4*D.card ≤ N+2 by omega)
    linarith only [castNat]
  calc
    _ ≤ ∑ ab ∈ S.offDiag, ∑ d ∈ D,fee d ab := by
      apply sum_le_sum
      intro ab hab
      split_ifs with h
      · have cap := single_le_sum (f := fun d => fee d ab)
          (fun k _ => by unfold fee; split <;> positivity) (gcd_in ab hab h)
        simpa [fee,Nat.gcd_dvd_left,Nat.gcd_dvd_right] using cap
      · exact sum_nonneg (fun d _ => by unfold fee; split <;> positivity)
    _ = ∑ d ∈ D, ∑ ab ∈ S.offDiag,fee d ab := sum_comm
    _ ≤ ∑ d ∈ D, ((N:ℝ)^2/4*(1/(d:ℝ))+(N:ℝ)/2) :=
      sum_le_sum fun d hd => distinct_multiple_charge S
        (show 0 < d by obtain ⟨k,hk⟩ := (rangeD d hd).1; omega) short
    _ = (N:ℝ)^2/4*(∑ d ∈ D, (1:ℝ)/d)+(D.card:ℝ)*((N:ℝ)/2) := by
      rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left (harmonic_between kp D rangeD) (by positivity : 0 ≤ (N:ℝ)^2/4)
      have c := mul_le_mul_of_nonneg_right countD (by positivity : (0:ℝ) ≤ N/2)
      linarith only [h,c]

/-- Equal-frequency collisions see only the shorter of the modulus and
frequency scales. -/
theorem box_matches (S F : Finset ℕ) {N K : ℕ} (np : 0 < N) (kp : 0 < K)
    (short : ∀ a ∈ S, N ≤ a ∧ a < 2*N ∧ Odd a)
    (positive : ∀ k ∈ F, 0 < k) (bounded : ∀ k ∈ F, k < 2*K) (card : F.card ≤ K) :
    (↑((((S ×ˢ F) ×ˢ (S ×ˢ F)).filter
      (fun p => p.1.2 * p.2.1 = p.2.2 * p.1.1)).card) : ℝ) ≤
      (K : ℝ) * N * (8 + min (log (N:ℝ)) (log (K:ℝ))) / 4 := by
  classical
  have norm := box_matches_quarter S F np short positive bounded card
  rw [add_min,mul_min_of_nonneg _ _ (by positivity),←min_div_div_right (by norm_num : (0:ℝ) ≤ 4)]
  refine le_min norm ?_
  let count (ab : ℕ×ℕ) := ((F ×ˢ F).filter (fun kl => kl.1 * ab.2 = kl.2 * ab.1)).card
  have equality : (((S ×ˢ F) ×ˢ (S ×ˢ F)).filter
      (fun p => p.1.2 * p.2.1 = p.2.2 * p.1.1)).card = ∑ ab ∈ S ×ˢ S, count ab := by
    simp_rw [count,card_eq_sum_ones,sum_filter,sum_product]
    exact sum_congr rfl fun _ _ => sum_comm
  have pair_cap (ab : ℕ×ℕ) (hab : ab ∈ S ×ˢ S) : count ab ≤ K := by
    have ap := np.trans_le (short _ (mem_product.mp hab).1).1
    have injected := card_le_card_of_injOn
      (s := (F ×ˢ F).filter (fun kl => kl.1 * ab.2 = kl.2 * ab.1)) (t := F) Prod.fst
      (fun kl hk => (mem_product.mp (mem_filter.mp hk).1).1)
      (fun kl hk xy hx eq => by
        have hkl := (mem_filter.mp hk).2
        have hxy := (mem_filter.mp hx).2
        have second := Nat.mul_right_cancel ap (hkl.symm.trans
          ((congrArg (fun z => z*ab.2) eq).trans hxy))
        exact Prod.ext eq second)
    exact injected.trans card
  have split : (∑ ab ∈ S.diag, (count ab:ℝ))+(∑ ab ∈ S.offDiag, (count ab:ℝ)) =
      ∑ ab ∈ S ×ˢ S, (count ab:ℝ) := by
    have off : S.offDiag = (S ×ˢ S).filter (fun ab => ¬ ab.1 = ab.2) := by
      ext ab
      simp only [mem_offDiag,mem_filter,mem_product]
      tauto
    rw [S.diag_eq_filter,off]
    exact sum_filter_add_sum_filter_not (S ×ˢ S) (fun ab => ab.1 = ab.2) _
  have nr : (0:ℝ) < N := by exact_mod_cast np
  have kr : (0:ℝ) ≤ K := Nat.cast_nonneg _
  have main : (∑ ab ∈ S.diag, (count ab:ℝ)) ≤ ((N:ℝ)+1)/2*K := by
    calc
      _ ≤ ∑ _ab ∈ S.diag, (K:ℝ) :=
        sum_le_sum fun ab hab => by
          have h := mem_diag.mp hab
          exact_mod_cast pair_cap ab (mem_product.mpr ⟨h.1,h.2 ▸ h.1⟩)
      _ = (S.card:ℝ)*K := by rw [sum_const,nsmul_eq_mul,diag_card]
      _ ≤ _ := mul_le_mul_of_nonneg_right (odd_box_card S np short) kr
  have off : (∑ ab ∈ S.offDiag, (count ab:ℝ)) ≤
      ((2:ℝ)*K/N)*((N:ℝ)^2/4*(1+log (K:ℝ)/2)+(N:ℝ)*(N+4)/8) := by
    calc
      _ ≤ ∑ ab ∈ S.offDiag, ((2:ℝ)*K/N) *
          (if N ≤ 2*K*(ab.1.gcd ab.2) then (ab.1.gcd ab.2:ℝ) else 0) := by
        apply sum_le_sum
        intro ab hab
        have aN := (short _ (mem_offDiag.mp hab).1).1
        have ap := np.trans_le aN
        split_ifs with cond
        · have ar : (N:ℝ) ≤ ab.1 := by exact_mod_cast aN
          have cap := matching_pairs_cast (a := ab.1) (b := ab.2) (T := 2*K) F ap
            positive (fun k hk => (bounded k hk).le)
          have scale := div_le_div_of_nonneg_left (show 0 ≤ (2:ℝ)*K by positivity) nr ar
          exact cap.trans (by push_cast; gcongr)
        · have zero : count ab = 0 := by
            apply card_eq_zero.mpr
            apply eq_empty_iff_forall_notMem.mpr
            intro kl hk
            obtain ⟨data,eq⟩ := mem_filter.mp hk
            have kmem := (mem_product.mp data).1
            exact cond (gcd_lower_of_equal_frequency ap aN (positive _ kmem) (bounded _ kmem) eq)
          simp [zero]
      _ = ((2:ℝ)*K/N)*∑ ab ∈ S.offDiag,
          (if N ≤ 2*K*(ab.1.gcd ab.2) then (ab.1.gcd ab.2:ℝ) else 0) := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (gcd_charge_window S kp short) (by positivity)
  rw [equality,Nat.cast_sum,←split]
  by_cases one : N = 1
  · subst N
    have empty : S.offDiag = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro ab hab
      obtain ⟨aS,bS,ne⟩ := mem_offDiag.mp hab
      have := short _ aS
      have := short _ bS
      omega
    have log0 : 0 ≤ log (K:ℝ) := log_nonneg (by exact_mod_cast kp)
    simp only [empty,sum_empty,add_zero] at main ⊢
    have enough : (K:ℝ) ≤ K*1*(8+log (K:ℝ))/4 := by
      nlinarith only [mul_nonneg kr log0,kr]
    norm_num at main enough ⊢
    exact main.trans enough
  · have large : (2:ℝ) ≤ N := by exact_mod_cast (show 2 ≤ N by omega)
    have expand : ((N:ℝ)+1)/2*K + (2*K/N)*((N:ℝ)^2/4*(1+log (K:ℝ)/2)+(N:ℝ)*(N+4)/8)
        = K*(5*(N:ℝ)/4+3/2+N*log (K:ℝ)/4) := by field_simp; ring
    refine (add_le_add main off).trans ?_
    rw [expand]
    calc
      _ ≤ K*(2*(N:ℝ)+N*log (K:ℝ)/4) := mul_le_mul_of_nonneg_left (by linarith only [large]) kr
      _ = _ := by ring

#print axioms gcd_lower_of_equal_frequency
#print axioms box_matches

end OppermannP2.FrequencyCollisionWindow
