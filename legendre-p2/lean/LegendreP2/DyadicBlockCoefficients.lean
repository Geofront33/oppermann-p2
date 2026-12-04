module

public import LegendreP2.DyadicBlockSource
public import LegendreP2.DyadicPrimeMass

@[expose] public section

namespace LegendreP2.DyadicBlockMachine
open Finset BlockSieve

theorem coeff_up (a b : ℕ) (hb : 0<b) : (a:ℝ)/b≤Elementary.up a b := by
  apply (div_le_iff₀ (Nat.cast_pos.mpr hb)).mpr
  exact_mod_cast (show a≤Elementary.up a b*b from by
    rw [Nat.mul_comm]; exact (ceilDiv_le_iff_le_mul hb).mp (le_refl (a ⌈/⌉ b)))

def S : ℕ := 2^43

def largeMass (v : ℕ) := Elementary.up S (v-1) + Elementary.up (78*S) ((v-1)^3)

def massNumerator (v : ℕ) :=
  if v≤88 then Elementary.up (S*(tally v (FiniteSieve.SimdReciprocal.bins 0)).2) (2^70)
  else largeMass v

theorem block_eq_dyadic {a : ℕ} (ha : 4<a) : blockPrimes (a+1)=DyadicPrimeMass.block a (a+1) := by
  classical
  ext p
  simp only [blockPrimes,mem_sdiff,cutoff_prefix,DyadicMass.mem_primesBelow,Nat.add_sub_cancel,
    DyadicPrimeMass.mem_block ha (Nat.le_succ _),DyadicPrimeMass.boundary]
  constructor
  · rintro ⟨⟨hp,h⟩,np⟩; exact ⟨hp,le_of_not_gt fun l=>np ⟨hp,l⟩,h⟩
  · rintro ⟨hp,l,r⟩; exact ⟨⟨hp,r⟩,fun h=>h.2.not_ge l⟩

theorem large_mass {C : ℝ} (hd : Cutpoints.Dusart56 C) {a : ℕ} (ha : 88≤a) :
    (∑p∈blockPrimes (a+1),(p:ℝ)⁻¹) ≤ 1/(a:ℝ)+78/(a:ℝ)^3 := by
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
  have logRatio := Real.log_le_sub_one_of_pos (div_pos aplus apos)
  rw [Real.log_div aplus.ne' apos.ne',show ((a+1:ℕ):ℝ)/a-1=1/a by push_cast; field_simp; ring] at logRatio
  rw [Real.log_mul (by norm_num) apos.ne',Real.log_mul (by norm_num) aplus.ne'] at err
  have den : (2/5:ℝ)/((a:ℝ)/4*Real.log 2)^3 ≤ 78/(a:ℝ)^3 := by
    have h : (0.69:ℝ)≤Real.log 2 := by linarith [Real.log_two_gt_d9]
    have q := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤0.69) h 3
    rw [mul_pow,div_pow]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [mul_nonneg (pow_pos apos 3).le (sub_nonneg.mpr q),pow_pos apos 3]
  rw [block_eq_dyadic (by omega : 4<a)]
  simp only [←one_div, DyadicPrimeMass.block,PrimeMass.bin_eq (Nat.floor_mono (mono _ _ (Nat.le_succ _)))]
  linarith

theorem mass_sound {C : ℝ} (hd : Cutpoints.Dusart56 C) {v : ℕ} (hv : 15≤v) :
    (S:ℝ)*(∑p∈blockPrimes v,(p:ℝ)⁻¹)≤massNumerator v := by
  by_cases small : v≤88
  · have exacts := congrArg Prod.snd (actual_tally (by omega : 1≤v) small)
    change (tally v _).2=∑p∈blockPrimes v,Elementary.up (2^70) p at exacts
    rw [massNumerator,if_pos small]
    apply le_trans _ (coeff_up _ _ (by positivity))
    push_cast
    rw [exacts,Nat.cast_sum]
    have h := Finset.sum_le_sum (s:=blockPrimes v) (fun p hp=>
      coeff_up (2^70) p (mem_block.mp hp).1.pos)
    push_cast at h
    have : (2:ℝ)^70 * ∑p∈blockPrimes v,(p:ℝ)⁻¹ ≤ ∑p∈blockPrimes v,(Elementary.up (2^70) p:ℝ) := by
      norm_num only [Nat.reducePow, Nat.cast_ofNat,div_eq_mul_inv,Finset.mul_sum] at h ⊢
      convert h using 2 <;> norm_num
    calc
      _ = (S:ℝ)*((2:ℝ)^70*∑p∈blockPrimes v,(p:ℝ)⁻¹)/(2:ℝ)^70 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left this (Nat.cast_nonneg S)) (by positivity)
      _ ≤ _ := by norm_num
  · obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : v≠0)
    have h := mul_le_mul_of_nonneg_left (large_mass hd (by omega : 88≤a)) (Nat.cast_nonneg S)
    rw [massNumerator,if_neg small,largeMass,Nat.succ_sub_one,Nat.cast_add]
    apply h.trans
    have first := coeff_up S a (by omega)
    have qa : 0<a := by omega
    have second := coeff_up (78*S) (a^3) (by positivity)
    push_cast at second
    rw [mul_add,mul_one_div]
    calc
      _ = (S:ℝ)/a+(78*S)/(a:ℝ)^3 := by ring
      _ ≤ _ := add_le_add first second

/-- Cardinalities are only used for explicit prime blocks. For an implicit
block the first omitted elementary coefficient is retained at every order. -/
def countCap (v : ℕ) : Option ℕ :=
  if v≤88 then some (tally v (FiniteSieve.SimdReciprocal.bins 0)).1 else none

def ell (m : ℕ) (cap : Option ℕ) (j : ℕ) : ℕ :=
  if cap.any (·<j) then 0 else (Elementary.enclose S 1 0 m j).2

def rhoNum (m : ℕ) := Elementary.up (S*S) (S-m)

def explicitCoeff (m : ℕ) (cap : Option ℕ) : Coeff :=
  ⟨fun j=>(ell m cap j:ℚ)/S,(rhoNum m:ℚ)/S⟩

private theorem density_lower {B : Finset ℕ} (pr : ∀p∈B,p.Prime) :
    1-(∑p∈B,(p:ℝ)⁻¹)≤V B := by
  induction B using Finset.induction_on with
  | empty => simp [V]
  | @insert p B fresh ih =>
    have old := ih (fun q h=>pr q (mem_insert_of_mem h))
    have positive : 0≤1-(p:ℝ)⁻¹ :=
      (sub_pos.mpr (inv_lt_one_of_one_lt₀ (by exact_mod_cast (pr p (mem_insert_self ..)).one_lt))).le
    rw [Finset.sum_insert fresh,V,Finset.prod_insert fresh]
    change _ ≤ (1-(p:ℝ)⁻¹)*V B
    refine le_trans ?_ (mul_le_mul_of_nonneg_left old positive)
    have non : 0≤(p:ℝ)⁻¹*(∑ q∈B,(q:ℝ)⁻¹) := by positivity
    linarith only [non]

theorem explicitCoeff_sound {B : Finset ℕ} (pr : ∀p∈B,p.Prime)
    {m : ℕ} {cap : Option ℕ} (size : ∀c,cap=some c → B.card≤c)
    (mass : (S:ℝ)*(∑p∈B,(p:ℝ)⁻¹)≤m) (small : m<S) : (explicitCoeff m cap).Sound B := by
  have s : 0<(S:ℝ) := by norm_num [S]
  constructor
  · intro j
    change coeff B j≤((ell m cap j:ℚ)/(S:ℚ):ℚ)
    push_cast
    apply (le_div_iff₀ s).mpr
    unfold ell
    split_ifs with sz
    · cases cap with
      | none => simp at sz
      | some c =>
        have lt : c<j := by simpa using sz
        have empty := Finset.powersetCard_eq_empty.mpr ((size c rfl).trans_lt lt)
        simp [coeff,empty]
    · rw [mul_comm]
      exact (Elementary.reciprocal_enclose (Q:=S) (X:=1) (low:=0) B (by decide) (by decide)
        (fun p hp=>(pr p hp).pos) (by simp only [Nat.cast_zero]; positivity) mass j).2
  · simp only [explicitCoeff,Rat.cast_div,Rat.cast_natCast]
    have invS : (∑p∈B,(p:ℝ)⁻¹)≤m/S := (le_div_iff₀ s).mpr (by simpa [mul_comm] using mass)
    have l := (density_lower pr)
    have sm : (m:ℝ)<S := Nat.cast_lt.mpr small
    have x : 0<1-(m:ℝ)/S := by rw [sub_pos,div_lt_one s]; exact sm
    have vp := V_pos pr
    have vs : 1-(m:ℝ)/S≤V B := by linarith only [l,invS]
    refine (inv_anti₀ x vs).trans ?_
    apply (le_div_iff₀ s).mpr
    have q := coeff_up (S*S) (S-m) (by omega)
    rw [Nat.cast_sub small.le,Nat.cast_mul] at q
    exact (show (1-(m:ℝ)/S)⁻¹*S=S*S/(S-m) by field_simp).le.trans q

theorem actual_coeff {C : ℝ} (hd : Cutpoints.Dusart56 C) {v : ℕ} (hv : 15≤v)
    (small : massNumerator v<S) : (explicitCoeff (massNumerator v) (countCap v)).Sound (blockPrimes v) := by
  apply explicitCoeff_sound (fun p hp=>(mem_block.mp hp).1) _ (mass_sound hd hv) small
  intro c eq
  by_cases h : v≤88
  · rw [countCap,if_pos h,Option.some.injEq] at eq
    rw [←eq,actual_tally (by omega) h]
  · simp [countCap,h] at eq

end LegendreP2.DyadicBlockMachine
