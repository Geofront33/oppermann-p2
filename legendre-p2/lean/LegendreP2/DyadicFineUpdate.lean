module

public import LegendreP2.DyadicBlockRun

@[expose] public section

namespace LegendreP2.DyadicBlockMachine.Fine
open Finset BlockSieve FiniteSieve
open SimdWords (digit)

/-- Non-compensated Bonferroni bounds need only an upper score, which can
have any fixed denominator. -/
def Word (g n K : ℕ) (P : Finset ℕ) (w : Pair) : Prop := ∀d s,0<d → d^g≤2^s → s<K →
  -((digit (lane w false) s:ℝ)/S)≤T n d P/V P-1 ∧ T n d P/V P-1≤(digit (lane w true) s:ℝ)/S

private theorem prod_score {g v i : ℕ} {B U : Finset ℕ} (h : ∀p∈B,p^g≤2^v)
    (mem : U∈B.powersetCard i) : (divisor U)^g≤2^(i*v) := by
  obtain ⟨sub,size⟩:=mem_powersetCard.mp mem
  rw [divisor,←Finset.prod_pow,←size,Nat.mul_comm U.card v,pow_mul]
  simpa only [Finset.prod_const] using Finset.prod_le_prod' (s:=U) (fun p hp=>h p (sub hp))

private theorem plain_partial (t : DyadicBlockMachine.Table) (m : ℕ) (cap : Option ℕ) (s v : ℕ) (b : Bool) (j : ℕ) :
    (∑i∈range (j+1),((ell m cap i:ℝ)/S)*((t (FiniteSieve.flip b i) (s+i*v):ℝ)/S)) ≤
      (partialNum t m cap s v b j:ℝ)/S := by
  have unit : 0<(S:ℝ) := by norm_num [S]
  induction j with
  | zero => simp [ell_zero,partialNum,FiniteSieve.flip,unit.ne']
  | succ j ih =>
    rw [sum_range_succ,partialNum,Nat.cast_add,add_div]
    have r := Rat.cast_le (K:=ℝ) |>.mpr (pmul_upper (t (FiniteSieve.flip b (j+1)) (s+(j+1)*v)) (ell m cap (j+1)))
    simp only [Rat.cast_div,Rat.cast_mul,Rat.cast_natCast] at r
    exact add_le_add ih (by simpa only [mul_comm] using r)

private theorem estimate {g n d s v m : ℕ} {P B : Finset ℕ} {cap : Option ℕ}
    (hd : 0<d) (sc : d^g≤2^s) (dis : Disjoint P B) (pr : ∀p∈P,p.Prime) (br : ∀p∈B,p.Prime)
    (score : ∀p∈B,p^g≤2^v) (good : (explicitCoeff m cap).Sound B) (t : DyadicBlockMachine.Table)
    (old : ∀d s,0<d → d^g≤2^s → -((t false s:ℝ)/S)≤T n d P/V P-1 ∧ T n d P/V P-1≤(t true s:ℝ)/S)
    (b : Bool) (j : ℕ) (par : b=decide (Even j)) :
    (-1:ℝ)^j*(T n d (P∪B)/V (P∪B)-1)≤(candidate t m cap s v b j:ℝ)/S := by
  let e := fun i=>(t (FiniteSieve.flip b i) (s+i*v):ℝ)/S
  have unit : 0<(S:ℝ) := by norm_num [S]
  have pv := V_pos pr
  have bv := V_pos br
  have prior (i : ℕ) (_ : i≤j+1) (U : Finset ℕ) (hU : U∈B.powersetCard i) :
       (-1:ℝ)^j*(-1:ℝ)^i*(T n (d*divisor U) P-V P) ≤ V P*e i := by
    have ix := prod_score score hU
    have w := old (d*divisor U) (s+i*v) (Nat.mul_pos hd (Finset.prod_pos (fun p hp=>(br _ ((mem_powersetCard.mp hU).1 hp)).pos)))
      (by simpa only [mul_pow,pow_add] using Nat.mul_le_mul sc ix)
    rw [div_sub_one pv.ne'] at w
    rw [←pow_add]
    have fe : FiniteSieve.flip b i=decide (Even (j+i)) := by
      by_cases h : Even j <;> by_cases k : Even i <;> simp [par,FiniteSieve.flip,Nat.even_add,h,k]
    by_cases y : Even (j+i)
    · simp only [y.neg_one_pow,one_mul,e,fe,decide_eq_true y]
      simpa [mul_comm] using (div_le_iff₀ pv).mp w.2
    · simp only [(Nat.not_even_iff_odd.mp y).neg_one_pow,neg_one_mul,e,fe,decide_eq_false y]
      have a := (le_div_iff₀ pv).mp w.1
      linarith
  have r := relative_block_update n d j (B.card+1) e hd dis pr br (by omega)
    (fun _ _ _ => (Finset.card_filter_le ..).trans (Nat.le_succ _)) (c:=0) (by norm_num) (by positivity) prior
  simp only [sub_zero,zero_mul,add_zero,mul_one] at r
  have major (i : ℕ) : coeff B i≤(ell m cap i:ℝ)/S := by
    simpa only [explicitCoeff,Rat.cast_div,Rat.cast_natCast] using good.major i
  have rat : (V B)⁻¹≤(rhoNum m:ℝ)/S := by
    simpa only [explicitCoeff,Rat.cast_div,Rat.cast_natCast] using good.ratio
  have part := (Finset.sum_le_sum (s:=range (j+1)) (fun i _ =>
    mul_le_mul_of_nonneg_right (major i) (by change 0≤(t _ _:ℝ)/S; positivity))).trans (plain_partial t m cap s v b j)
  have full := add_le_add part (major (j+1))
  have pos (i : ℕ) : 0≤coeff B i := by unfold coeff; positivity
  have non : 0≤ (∑ i∈range (j+1),coeff B i*e i)+coeff B (j+1) :=
    add_nonneg (sum_nonneg (fun i _=>mul_nonneg (pos i) (by dsimp [e]; positivity))) (pos _)
  rw [div_eq_mul_inv] at r
  refine r.trans ((mul_le_mul full rat (inv_nonneg.mpr bv.le) (non.trans full)).trans ?_)
  rw [←add_div,←Nat.cast_add]
  simpa only [candidate,Rat.cast_div,Rat.cast_mul,Rat.cast_natCast] using
    (Rat.cast_le (K:=ℝ) |>.mpr (pmul_upper (partialNum t m cap s v b j+ell m cap (j+1)) (rhoNum m)))

theorem step {g n v K m : ℕ} {P B : Finset ℕ} {w r : Pair} {cap : Option ℕ}
    (hn : 0<n) (dis : Disjoint P B) (pr : ∀p∈P,p.Prime) (br : ∀p∈B,p.Prime)
    (sc : ∀p∈B,p^g≤2^v) (good : (explicitCoeff m cap).Sound B)
    (old : Word g n K P w) (run : blockStage K m cap v w=some r) : Word g n K (P∪B) r := by
  let U := ⌈((n^2+2*n:ℕ):ℝ)*2/V P⌉₊
  let t := extendWord K U w
  have non (d : ℕ) (Q : Finset ℕ) (qp : ∀p∈Q,p.Prime) : 0≤T n d Q/V Q := by
    apply div_nonneg _ (V_pos qp).le
    apply mul_nonneg (by positivity)
    apply Finset.sum_nonneg; intro m _
    split_ifs
    · exact div_nonneg (le_max_left ..) (Nat.cast_nonneg _)
    · rfl
  have tot (d s : ℕ) (hd : 0<d) (hs : d^g≤2^s) :
      -((t false s:ℝ)/S)≤T n d P/V P-1 ∧ T n d P/V P-1≤(t true s:ℝ)/S := by
    by_cases h : s<K
    · simpa [t,extendWord,h] using old d s hd hs h
    · simp only [t,extendWord,if_neg h,Bool.false_eq_true,if_false,if_true,Nat.cast_mul,
        div_self (by norm_num [S] : (S:ℝ)≠0),mul_div_cancel_right₀ _ (by norm_num [S]: (S:ℝ)≠0)]
      exact ⟨by linarith only [non d P pr],(universal_upper P pr hn).trans (Nat.le_ceil _)⟩
  have checked := stage_legal (t:=t) (fun b i hi=>by simp [t,extendWord,hi]) run
  intro d s hd hs hl
  have bound b j (par : b=decide (Even j)) {p : ℕ} (num : candidate t m cap s v b j≤p) :=
    (estimate hd hs dis pr br sc good t tot b j par).trans
      (div_le_div_of_nonneg_right (Nat.cast_le (α:=ℝ)|>.mpr num) (Nat.cast_nonneg S))
  constructor
  · rcases checked false s hl with ⟨_,base⟩|⟨j,par,num⟩
    · have x := (one_le_div (by norm_num [S] : 0<(S:ℝ))).mpr (Nat.cast_le (α:=ℝ)|>.mpr base)
      have nn := non d (P∪B) (fun p hp=>(mem_union.mp hp).elim (pr p) (br p))
      linarith only [x,nn]
    · have h : ¬Even j := by simpa using par.symm
      have q := bound _ _ par num
      rw [(Nat.not_even_iff_odd.mp h).neg_one_pow,neg_one_mul] at q
      linarith
  · rcases checked true s hl with ⟨bad,_⟩|⟨j,par,num⟩
    · contradiction
    · have h : Even j := by simpa using par.symm
      simpa only [h.neg_one_pow,one_mul] using bound _ _ par num

end LegendreP2.DyadicBlockMachine.Fine
