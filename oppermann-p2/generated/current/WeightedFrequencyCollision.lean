import FrequencyCollisionWindow
import OppermannP2.Analytic.HeadTail.ScoreSieveOddReciprocalMomentExperiment
import Batteries.Tactic.OpenPrivate

namespace OppermannP2.WeightedFrequencyCollision

open Finset Real
open PrefixFrequencyDiagonal (odds mem_odds)
open FrequencyCollisionWindow (gcd_lower_of_equal_frequency)
open private odd_sub_dvd from ImprovedFrequencyDiagonal
open private harmonic_between odd_gcd_range from FrequencyCollisionWindow
open private matching_pairs_cast from OppermannP2.Analytic.HeadTail.PrefixFrequencyDiagonal

private theorem progression_harmonic {a g L N : ℕ}
    (np : 0 < N) (gp : 0 < g) (low : N ≤ a) (last : a+2*g*L ≤ 2*N) :
    (∑ j ∈ range L, (1:ℝ)/(↑(a+2*g*(j+1):ℕ):ℝ)) ≤ log 2/(2*(g:ℝ)) := by
  let x (j : ℕ) := (a:ℝ)+2*(g:ℝ)*j
  have gR : (0:ℝ) < 2*(g:ℝ) := by positivity
  have xp (j : ℕ) : 0 < x j := by unfold x; positivity [np.trans_le low]
  have step (j : ℕ) : 1/(x (j+1)) ≤ (log (x (j+1))-log (x j))/(2*(g:ℝ)) := by
    have hl := Real.log_le_sub_one_of_pos (div_pos (xp j) (xp (j+1)))
    rw [log_div (xp j).ne' (xp (j+1)).ne'] at hl
    have diff : x (j+1)-x j = 2*(g:ℝ) := by unfold x; push_cast; ring
    have ident : x j/x (j+1)-1 = -(2*(g:ℝ)/x (j+1)) := by
      calc
        _ = (x j-x (j+1))/x (j+1) := by rw [sub_div,div_self (xp (j+1)).ne']
        _ = _ := by rw [show x j-x (j+1) = -(2*(g:ℝ)) by linarith only [diff],neg_div]
    rw [ident] at hl
    apply (le_div_iff₀ gR).mpr
    simpa [div_eq_mul_inv,mul_comm] using (neg_le_neg hl)
  have cap : log (x L)-log (x 0) ≤ log 2 := by
    rw [←log_div (xp L).ne' (xp 0).ne']
    apply log_le_log (div_pos (xp L) (xp 0))
    apply (div_le_iff₀ (xp 0)).mpr
    have lastR : (a:ℝ)+2*(g:ℝ)*L ≤ 2*(N:ℝ) := by exact_mod_cast last
    have lowR : (N:ℝ) ≤ a := by exact_mod_cast low
    unfold x
    simp only [Nat.cast_zero,mul_zero,add_zero]
    linarith only [lastR,lowR]
  calc
    _ = ∑ j ∈ range L, 1/x (j+1) := by simp [x,Nat.cast_add,Nat.cast_mul]
    _ ≤ ∑ j ∈ range L, (log (x (j+1))-log (x j))/(2*(g:ℝ)) :=
      sum_le_sum fun j _ => step j
    _ = (log (x L)-log (x 0))/(2*(g:ℝ)) := by
      simp only [div_eq_mul_inv,←sum_mul]
      rw [sum_range_sub (fun j => log (x j))]
    _ ≤ _ := div_le_div_of_nonneg_right cap gR.le

/-- With the first odd multiple removed, each remaining reciprocal is
paid by the preceding gap of length twice the common divisor. -/
private theorem reciprocal_after_first (C : Finset ℕ) {N g : ℕ}
    (np : 0 < N) (gp : 0 < g) (nonempty : C.Nonempty)
    (support : ∀ d ∈ C, N ≤ d ∧ d < 2*N ∧ Odd d ∧ g ∣ d) :
    (∑ d ∈ C.erase (C.min' nonempty), (1:ℝ)/d) ≤ log 2/(2*(g:ℝ)) := by
  let a := C.min' nonempty
  have ha : a ∈ C := min'_mem C nonempty
  obtain ⟨low, up, odd, divides⟩ := support a ha
  let L := (2*N-1-a)/(2*g)
  have last : a+2*g*L ≤ 2*N := by
    have h := Nat.div_mul_le_self (2*N-1-a) (2*g)
    rw [mul_comm] at h
    change a + 2*g*((2*N-1-a)/(2*g)) ≤ 2*N
    omega
  let emb : ℕ ↪ ℕ := ⟨fun j => a+2*g*(j+1), by
    intro j k eq
    change a+2*g*(j+1)=a+2*g*(k+1) at eq
    have h := Nat.mul_left_cancel (show 0 < 2*g by positivity) (Nat.add_left_cancel eq)
    omega⟩
  have point (j : ℕ) : emb j = a+2*g*(j+1) := rfl
  have covered : C.erase a ⊆ (range L).map emb := by
    intro d hd
    obtain ⟨ne, mem⟩ := mem_erase.mp hd
    obtain ⟨_, hi, od, dd⟩ := support d mem
    have le : a ≤ d := min'_le C d mem
    have gap : 2*g ∣ d-a := odd_sub_dvd od odd dd divides
    let k := (d-a)/(2*g)
    have restore : 2*g*k = d-a := by simpa [k,mul_comm] using Nat.div_mul_cancel gap
    have kp : 0 < k := by by_contra! h; rw [Nat.eq_zero_of_le_zero h,mul_zero] at restore; omega
    have kL : k ≤ L := Nat.div_le_div_right (by omega : d-a ≤ 2*N-1-a)
    refine mem_map.mpr ⟨k-1,mem_range.mpr (by omega),?_⟩
    rw [point,show k-1+1=k by omega,restore]
    omega
  have cmp : (∑ d ∈ C.erase a, (1:ℝ)/d) ≤ ∑ d ∈ (range L).map emb,(1:ℝ)/d :=
    sum_le_sum_of_subset_of_nonneg covered (fun d _ _ => by positivity)
  rw [sum_map] at cmp
  simp only [point] at cmp
  exact cmp.trans (progression_harmonic np gp low last)

private theorem weighted_distinct_charge (S : Finset ℕ) {N g : ℕ} (np : 0 < N)
    (gp : 0 < g) (short : ∀ a ∈ S, N ≤ a ∧ a < 2*N ∧ Odd a) :
    (∑ ab ∈ S.offDiag, if g ∣ ab.1 ∧ g ∣ ab.2 then (g:ℝ)/((ab.1:ℝ)*ab.2) else 0) ≤
      (log 2)^2/(4*(g:ℝ))+log 2/(N:ℝ) := by
  classical
  let C := S.filter (fun a => g ∣ a)
  have exact_filter : S.offDiag.filter (fun ab => g ∣ ab.1 ∧ g ∣ ab.2)=C.offDiag := by
    ext ab
    simp only [C,mem_filter,mem_offDiag]
    tauto
  rw [←sum_filter,exact_filter]
  by_cases nonempty : C.Nonempty
  · let first := C.min' nonempty
    have fm : first ∈ C := min'_mem C nonempty
    let w (d : ℕ) := (1:ℝ)/d
    let T := ∑ d ∈ C.erase first,w d
    let V := log 2/(2*(g:ℝ))
    have V0 : 0 ≤ V := div_nonneg (log_nonneg (by norm_num)) (by positivity)
    have T0 : 0 ≤ T := sum_nonneg (fun d _ => by unfold w; positivity)
    have support (d : ℕ) (hd : d ∈ C) : N ≤ d ∧ d < 2*N ∧ Odd d ∧ g ∣ d := by
      obtain ⟨inS,dvd⟩ := mem_filter.mp hd
      obtain ⟨lo,hi,od⟩ := short d inS
      exact ⟨lo,hi,od,dvd⟩
    have tail : T ≤ V := reciprocal_after_first C np gp nonempty support
    have firstBound : w first ≤ 1/(N:ℝ) := by
      unfold w
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (support first fm).1)
    have diag : (w first)^2 ≤ ∑ ab ∈ C.diag,w ab.1*w ab.2 := by
      simpa [pow_two] using single_le_sum (f := fun ab : ℕ×ℕ => w ab.1*w ab.2)
        (fun ab _ => by unfold w; positivity) (show (first,first) ∈ C.diag by simp [fm])
    have total : (∑ ab ∈ C.diag,w ab.1*w ab.2)+(∑ ab ∈ C.offDiag,w ab.1*w ab.2) =
        (∑ d ∈ C,w d)^2 := by
      have off : C.offDiag = (C ×ˢ C).filter (fun ab => ¬ab.1=ab.2) := by
        ext ab
        simp only [mem_offDiag,mem_filter,mem_product]
        tauto
      rw [C.diag_eq_filter,off,sum_filter_add_sum_filter_not]
      simp only [sum_product,←mul_sum,←sum_mul,pow_two]
    have sumErase : (∑ d ∈ C,w d)=T+w first := (sum_erase_add C w fm).symm
    rw [sumErase] at total
    have small : (∑ ab ∈ C.offDiag,w ab.1*w ab.2) ≤ T^2+2*w first*T := by
      nlinarith only [diag,total]
    calc
      _ = (g:ℝ)*(∑ ab ∈ C.offDiag,w ab.1*w ab.2) := by
        rw [mul_sum]
        exact sum_congr rfl fun ab _ => by unfold w; ring
      _ ≤ (g:ℝ)*(V^2+2*(1/(N:ℝ))*V) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply small.trans
        exact add_le_add (pow_le_pow_left₀ T0 tail 2)
          (mul_le_mul (mul_le_mul_of_nonneg_left firstBound (by norm_num)) tail T0 (by positivity))
      _ = _ := by unfold V; field_simp; ring
  · have empty : C=∅ := not_nonempty_iff_eq_empty.mp nonempty
    rw [empty,offDiag_empty,sum_empty]
    positivity [log_nonneg (show (1:ℝ) ≤ 2 by norm_num)]

private theorem weighted_gcd_window (S : Finset ℕ) {N K : ℕ} (np : 0 < N) (kp : 0 < K)
    (short : ∀ a ∈ S, N ≤ a ∧ a < 2*N ∧ Odd a) :
    (∑ ab ∈ S.offDiag, if N ≤ 2*K*(ab.1.gcd ab.2) then
      (ab.1.gcd ab.2:ℝ)/((ab.1:ℝ)*ab.2) else 0) ≤
      (log 2)^2/4*(1+min (log (N:ℝ)) (log (K:ℝ))/2)+log 2*((N:ℝ)+2)/(4*N) := by
  classical
  let D := (odds ((N+2)/4)).filter fun d => 2*d ≤ N ∧ N ≤ 2*K*d
  let fee (d : ℕ) (ab : ℕ×ℕ) : ℝ :=
    if d ∣ ab.1 ∧ d ∣ ab.2 then (d:ℝ)/((ab.1:ℝ)*ab.2) else 0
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
  have countD : (D.card:ℝ) ≤ ((N:ℝ)+2)/4 := by
    have cardNat : D.card ≤ (N+2)/4 := (card_filter_le _ _).trans_eq (by simp [odds])
    have castNat : (4:ℝ)*D.card ≤ (N:ℝ)+2 := by
      exact_mod_cast (show 4*D.card ≤ N+2 by omega)
    linarith only [castNat]
  have harmonic : (∑ d ∈ D, (1:ℝ)/d) ≤ 1+min (log (N:ℝ)) (log (K:ℝ))/2 := by
    have cn (d) (hd : d ∈ D) : Odd d ∧ 2*d ≤ N ∧ N ≤ 2*N*d := by
      have h := rangeD d hd
      have d1 : 1 ≤ d := by obtain ⟨j,hj⟩ := h.1; omega
      refine ⟨h.1,h.2.1,?_⟩
      calc
        N ≤ 2*N := by omega
        _ ≤ (2*N)*d := by simpa using Nat.mul_le_mul_left (2*N) d1
    rw [min_def]
    split
    · exact harmonic_between np D cn
    · exact harmonic_between kp D rangeD
  have lp : 0 ≤ log (2:ℝ) := log_nonneg (by norm_num)
  calc
    _ ≤ ∑ ab ∈ S.offDiag,∑ d ∈ D,fee d ab := by
      apply sum_le_sum
      intro ab hab
      split_ifs with h
      · have cap := single_le_sum (f := fun d => fee d ab)
          (fun k _ => by unfold fee; split <;> positivity) (gcd_in ab hab h)
        simpa [fee,Nat.gcd_dvd_left,Nat.gcd_dvd_right] using cap
      · exact sum_nonneg (fun d _ => by unfold fee; split <;> positivity)
    _ = ∑ d ∈ D,∑ ab ∈ S.offDiag,fee d ab := sum_comm
    _ ≤ ∑ d ∈ D,((log 2)^2/(4*(d:ℝ))+log 2/(N:ℝ)) :=
      sum_le_sum fun d hd => weighted_distinct_charge S np
        (show 0 < d by obtain ⟨j,hj⟩ := (rangeD d hd).1; omega) short
    _ = (log 2)^2/4*(∑ d ∈ D,(1:ℝ)/d)+(D.card:ℝ)*(log 2/(N:ℝ)) := by
      rw [sum_add_distrib,mul_sum,sum_const,nsmul_eq_mul]
      congr 1
      exact sum_congr rfl fun _ _ => by ring
    _ ≤ _ := by
      have a := mul_le_mul_of_nonneg_left harmonic (by positivity : 0 ≤ (log 2)^2/4)
      have b := mul_le_mul_of_nonneg_right countD (by positivity : 0 ≤ log 2/(N:ℝ))
      exact (add_le_add a b).trans_eq (by ring)

/-- Keep the actual reciprocal weights of the short moduli in the
equal-frequency contribution. The dyadic boxes have even left endpoints. -/
theorem weighted_matches (S F : Finset ℕ) {N K : ℕ} (size : 16 ≤ N) (even : Even N) (kp : 0 < K)
    (short : ∀ a ∈ S, N ≤ a ∧ a < 2*N ∧ Odd a)
    (positive : ∀ k ∈ F, 0 < k) (bounded : ∀ k ∈ F, k < 2*K) (card : F.card ≤ K) :
    (∑ q ∈ S ×ˢ F,∑ v ∈ S ×ˢ F,
        if q.2*v.1=v.2*q.1 then (1:ℝ)/((q.1:ℝ)*v.1) else 0) ≤
      (K:ℝ)/(4*N)*(3.8+0.481*min (log (N:ℝ)) (log (K:ℝ))) := by
  classical
  have np : 0 < N := by omega
  have nr : (0:ℝ) < N := by exact_mod_cast np
  have kr : 0 ≤ (K:ℝ) := Nat.cast_nonneg _
  let count (ab : ℕ×ℕ) := ((F ×ˢ F).filter (fun kl => kl.1*ab.2=kl.2*ab.1)).card
  let charge (ab : ℕ×ℕ) := (count ab:ℝ)/((ab.1:ℝ)*ab.2)
  let z := min (log (N:ℝ)) (log (K:ℝ))
  have z0 : 0 ≤ z := le_min (log_nonneg (by exact_mod_cast np)) (log_nonneg (by exact_mod_cast kp))
  have rearrange : (∑ q ∈ S ×ˢ F,∑ v ∈ S ×ˢ F,
        if q.2*v.1=v.2*q.1 then (1:ℝ)/((q.1:ℝ)*v.1) else 0) =
          ∑ ab ∈ S ×ˢ S,charge ab := by
    have pair_sum (a d : ℕ) : (∑ k ∈ F,∑ l ∈ F,
        if k*d=l*a then (1:ℝ)/((a:ℝ)*d) else 0)=charge (a,d) := by
      rw [←sum_product F F (fun kl => if kl.1*d=kl.2*a then (1:ℝ)/((a:ℝ)*d) else 0)]
      rw [←sum_filter,sum_const,nsmul_eq_mul]
      unfold charge count
      ring
    simp only [sum_product]
    apply sum_congr rfl
    intro a ha
    rw [sum_comm]
    exact sum_congr rfl fun d _ => pair_sum a d
  have split : (∑ ab ∈ S.diag,charge ab)+(∑ ab ∈ S.offDiag,charge ab) =
      ∑ ab ∈ S ×ˢ S,charge ab := by
    have off : S.offDiag=(S ×ˢ S).filter (fun ab => ¬ab.1=ab.2) := by
      ext ab
      simp only [mem_offDiag,mem_filter,mem_product]
      tauto
    rw [S.diag_eq_filter,off,sum_filter_add_sum_filter_not]
  have eq_count (d : ℕ) (hd : d ∈ S) : count (d,d) ≤ K := by
    have dp := np.trans_le (short _ hd).1
    have cap := card_le_card_of_injOn
      (s := (F ×ˢ F).filter (fun kl => kl.1*d=kl.2*d)) (t := F) Prod.fst
      (fun kl hk => (mem_product.mp (mem_filter.mp hk).1).1)
      (fun kl hk xy hx eq => by
        have hkl := Nat.mul_right_cancel dp (mem_filter.mp hk).2
        have hxy := Nat.mul_right_cancel dp (mem_filter.mp hx).2
        exact Prod.ext eq (hkl.symm.trans (eq.trans hxy)))
    exact cap.trans card
  have main : (∑ ab ∈ S.diag,charge ab) ≤ (K:ℝ)/(4*N) := by
    rw [Finset.diag,sum_map]
    change (∑ d ∈ S,charge (d,d)) ≤ _
    calc
      _ ≤ ∑ d ∈ S,(K:ℝ)*(1/(d:ℝ)^2) := by
        apply sum_le_sum
        intro d hd
        have h : ((count (d,d):ℕ):ℝ) ≤ K := by exact_mod_cast eq_count d hd
        simpa [charge,pow_two,div_eq_mul_inv] using
          (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (1:ℝ)/((d:ℝ)*d)))
      _ = (K:ℝ)*(∑ d ∈ S,1/(d:ℝ)^2) := by rw [mul_sum]
      _ ≤ _ := by
        have raw := ScoreSieveOddReciprocalMomentExperiment.odd_square_reciprocal_sum S np even short
        simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left raw kr
  have off : (∑ ab ∈ S.offDiag,charge ab) ≤
      (2*(K:ℝ)/N)*((log 2)^2/4*(1+z/2)+log 2*((N:ℝ)+2)/(4*N)) := by
    calc
      _ ≤ ∑ ab ∈ S.offDiag, (2*(K:ℝ)/N)*(if N ≤ 2*K*(ab.1.gcd ab.2) then
          (ab.1.gcd ab.2:ℝ)/((ab.1:ℝ)*ab.2) else 0) := by
        apply sum_le_sum
        intro ab hab
        have aN := (short _ (mem_offDiag.mp hab).1).1
        have ap := np.trans_le aN
        split_ifs with cond
        · have ar : (N:ℝ) ≤ ab.1 := by exact_mod_cast aN
          have cap := matching_pairs_cast (a := ab.1) (b := ab.2) (T := 2*K) F ap
            positive (fun k hk => (bounded k hk).le)
          have scale := div_le_div_of_nonneg_left (show 0 ≤ (2:ℝ)*K by positivity) nr ar
          have comb : (count ab:ℝ) ≤ (2*(K:ℝ)/N)*(ab.1.gcd ab.2:ℝ) :=
            cap.trans (by push_cast; gcongr)
          unfold charge
          rw [←mul_div_assoc]
          exact div_le_div_of_nonneg_right comb (by positivity)
        · have zero : count ab = 0 := by
            apply card_eq_zero.mpr
            apply eq_empty_iff_forall_notMem.mpr
            intro kl hk
            obtain ⟨data,eq⟩ := mem_filter.mp hk
            have kmem := (mem_product.mp data).1
            exact cond (gcd_lower_of_equal_frequency ap aN (positive _ kmem) (bounded _ kmem) eq)
          simp [charge,zero]
      _ = (2*(K:ℝ)/N)*∑ ab ∈ S.offDiag, if N ≤ 2*K*(ab.1.gcd ab.2) then
          (ab.1.gcd ab.2:ℝ)/((ab.1:ℝ)*ab.2) else 0 := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (weighted_gcd_window S np kp short) (by positivity)
  rw [rearrange,←split]
  have l0 : 0 ≤ log (2:ℝ) := log_nonneg (by norm_num)
  have l1 : log (2:ℝ) ≤ 0.69315 := by linarith only [Real.log_two_lt_d9]
  have l2 : (log (2:ℝ))^2 ≤ 0.481 := (pow_le_pow_left₀ l0 l1 2).trans (by norm_num)
  have n16 : (16:ℝ) ≤ N := by exact_mod_cast size
  have r : log (2:ℝ)/(N:ℝ) ≤ 0.69315/16 :=
    (div_le_div_of_nonneg_right l1 nr.le).trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) n16)
  have c : 1+2*(log (2:ℝ))^2+2*log 2+4*(log 2/N) ≤ 3.8 := by linarith only [l1,l2,r]
  have identity :
      (K:ℝ)/(4*N)+(2*(K:ℝ)/N)*((log 2)^2/4*(1+z/2)+log 2*((N:ℝ)+2)/(4*N)) =
        (K:ℝ)/(4*N)*(1+2*(log 2)^2+2*log 2+4*(log 2/N)+(log 2)^2*z) := by
    field_simp
    ring
  refine (add_le_add main off).trans ?_
  rw [identity]
  exact mul_le_mul_of_nonneg_left (add_le_add c (mul_le_mul_of_nonneg_right l2 z0)) (by positivity)

#print axioms weighted_matches

end OppermannP2.WeightedFrequencyCollision
