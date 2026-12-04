module

public import LegendreP2.DyadicFineBank

@[expose] public section

namespace LegendreP2.DyadicBlockMachine.Fine
open Finset BlockSieve
def wideMass (v : ℕ) := let a:=v-1
  Elementary.up S a+Elementary.up (79*S) (a^3)- S/(2*a^2)

theorem sharper_mass {C : ℝ} (hd : Cutpoints.Dusart56 C) {a : ℕ} (ha : 88≤a) :
    (∑p∈blockPrimes (a+1),(p:ℝ)⁻¹) ≤ 1/(a:ℝ)-1/(2*(a:ℝ)^2)+79/(a:ℝ)^3 := by
  have apos : 0<(a:ℝ) := by exact_mod_cast (by omega : 0<a)
  have edge (k : ℕ) : Cutpoints.edge (32*(k:ℝ))=DyadicPrimeMass.boundary k := by
    unfold Cutpoints.edge DyadicPrimeMass.boundary; congr 1; ring
  have mono (i j : ℕ) (q : i≤j) : DyadicPrimeMass.boundary i ≤ DyadicPrimeMass.boundary j := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr q) (by norm_num)
  have start : (2278383:ℝ) ≤ Cutpoints.edge (32*(a:ℝ)) := by
    rw [edge]
    refine le_trans ?_ (mono 88 a ha)
    norm_num [DyadicPrimeMass.boundary,show (88:ℝ)/4=(22:ℕ) by norm_num,Real.rpow_natCast]
  have err := (abs_le.mp (PrimeMass.uniform_error (a:=32*(a:ℝ)) (v:=32*((a+1:ℕ):ℝ))
    hd (by positivity) (by push_cast; linarith) start)).2
  rw [edge,edge,DyadicPrimeMass.boundary_log] at err
  have aplus : 0<((a+1:ℕ):ℝ) := by positivity
  have lr:= (DyadicPrimeMass.log_bounds (show 0≤1/(a:ℝ) by positivity)).2
  rw [show 1+1/(a:ℝ)=((a+1:ℕ):ℝ)/a by push_cast;field_simp,Real.log_div aplus.ne' apos.ne'] at lr
  have pos3 : 0≤1/(a:ℝ)^3 := by positivity
  rw [Real.log_mul (by norm_num) apos.ne',Real.log_mul (by norm_num) aplus.ne'] at err
  have den : (2/5:ℝ)/((a:ℝ)/4*Real.log 2)^3 ≤ 78/(a:ℝ)^3 := by
    have h : (0.69:ℝ)≤Real.log 2 := by linarith [Real.log_two_gt_d9]
    have q := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤0.69) h 3
    rw [mul_pow,div_pow]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [mul_nonneg (pow_pos apos 3).le (sub_nonneg.mpr q),pow_pos apos 3]
  rw [block_eq_dyadic (by omega : 4<a)]
  simp only [←one_div, DyadicPrimeMass.block,PrimeMass.bin_eq (Nat.floor_mono (mono _ _ (Nat.le_succ _)))]
  have cum := err.trans den
  simp only [one_div,div_eq_mul_inv,mul_inv_rev,←inv_pow,one_mul] at lr pos3 cum ⊢
  linarith only [cum,lr,pos3]

theorem wide_sound {C : ℝ} (d : Cutpoints.Dusart56 C) {v : ℕ} (large : 88<v) (fits : wideMass v<S) :
    (explicitCoeff (wideMass v) none).Sound (blockPrimes v) := by
  apply explicitCoeff_sound (fun p hp=>(mem_block.mp hp).1) (by simp) _ fits
  obtain ⟨a,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : v≠0)
  have pos : 0<a := by omega
  have p : 0<(a:ℝ) := Nat.cast_pos.mpr pos
  let U:=Elementary.up S a + Elementary.up (79*S) (a^3)
  let L:=S/(2*a^2)
  have low : (L:ℝ)≤(S:ℝ)/(2*(a:ℝ)^2) := by
    apply (le_div_iff₀ (by positivity)).mpr
    exact_mod_cast Nat.div_mul_le_self S (2*a^2)
  have up1:=coeff_up S a pos
  have up2:=coeff_up (79*S) (a^3) (by positivity)
  push_cast at up2
  have upper : (S:ℝ)*(∑p∈blockPrimes (a+1),(p:ℝ)⁻¹)≤(U:ℝ)-(L:ℝ) := by
    have analytic:=mul_le_mul_of_nonneg_left (sharper_mass d (by omega : 88≤a)) (Nat.cast_nonneg S)
    dsimp [U];push_cast
    calc
      _ ≤ _ := analytic
      _ = (S:ℝ)/a-(S:ℝ)/(2*(a:ℝ)^2)+79*S/(a:ℝ)^3 := by ring
      _ ≤ _ := by linarith only [up1,up2,low]
  change _ ≤ ((U-L:ℕ):ℝ)
  by_cases ok : L≤U
  · rwa [Nat.cast_sub ok]
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge ok),Nat.cast_zero]
    exact upper.trans (sub_nonpos.mpr (Nat.cast_le.mpr (le_of_not_ge ok)))

end LegendreP2.DyadicBlockMachine.Fine
