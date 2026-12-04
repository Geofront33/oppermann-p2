module

public import LegendreP2.DyadicBlockMarks
public import LegendreP2.DyadicBlockRefundCell

@[expose] public section

namespace LegendreP2.DyadicBlockMachine
open Finset BlockSieve DoubleMark
open FiniteSieve.SimdWords (digit)

private theorem raw_pos (n d : ℕ) (P : Finset ℕ) : 0≤raw n d P := by
  apply sum_nonneg; intro m _
  split_ifs
  · exact div_nonneg (le_max_left ..) (Nat.cast_nonneg _)
  · rfl

theorem prefix_mono {a b : ℕ} (h : a≤b) : prefixPrimes a ⊆ prefixPrimes b := by
  intro p hp; obtain ⟨pr,up⟩:=mem_prefix.mp hp
  exact mem_prefix.mpr ⟨pr,up.trans_le (Nat.pow_le_pow_right (by decide) h)⟩

theorem markRange_split (n z Y : ℕ) {l m u : ℕ} (lm : l≤m) (mu : m≤u) :
    markRange n z Y l u = markRange n z Y l m + markRange n z Y m u := by
  have split : prefixPrimes u \ prefixPrimes l =
      (prefixPrimes m \ prefixPrimes l) ∪ (prefixPrimes u \ prefixPrimes m) := by
    ext p; simp only [mem_sdiff,mem_union]; have a := @prefix_mono _ _ lm p
    have b := @prefix_mono _ _ mu p; tauto
  have dis : Disjoint (prefixPrimes m \ prefixPrimes l) (prefixPrimes u \ prefixPrimes m) :=
    disjoint_left.mpr fun p h k=>(mem_sdiff.mp k).2 (mem_sdiff.mp h).1
  unfold markRange; rw [split,sum_union dis]

theorem markRange_quarters (n z Y l : ℕ) {u : ℕ} (lu : l≤u) :
    markRange n z Y l u = ∑v∈Ioc l u,markRange n z Y (v-1) v := by
  induction u,lu using Nat.le_induction with
  | base => simp [markRange]
  | succ u h ih => rw [markRange_split n z Y h (Nat.le_succ u),ih,sum_Ioc_succ_top h,Nat.succ_sub_one]

theorem actual_markRange (n a Y : ℕ) (hy : 0<Y) :
    (∑m∈Dyadic.survivors n a,WindowMass.weight n m*WeightedCertificate.debit Y m) ≤
      (Y:ℝ)*markRange n (Dyadic.Z a) Y (Dyadic.Z a) Y := by
  classical
  let z := Dyadic.Z a
  let R := prefixPrimes Y \ prefixPrimes z
  let P := DyadicMass.marks n a
  let f := fun p=>(max 0 ((Y:ℝ)-score p))*raw n p (prefixPrimes z)
  have ep : DyadicMass.primesBelow (Dyadic.cutoff a)=prefixPrimes z := (cutoff_prefix z).symm
  have fe (p : ℕ) : 0≤f p := mul_nonneg (le_max_left ..) (raw_pos ..)
  rw [DyadicMass.actual_debit,ep]
  change (∑p∈P,f p)≤_
  have eq : (∑p∈P,f p)=(∑p∈P.filter (·∈R),f p) := by
    rw [sum_filter]; apply sum_congr rfl
    intro p hp
    by_cases inR : p∈R
    · simp [inR]
    · rw [if_neg inR]
      obtain ⟨_,pr,lower⟩:=mem_filter.mp hp
      have out : p∉prefixPrimes z := fun h=>lower.not_gt (DyadicMass.mem_primesBelow.mp (ep ▸ h)).2
      have big : ¬(p:ℝ)<DyadicPrimeMass.boundary Y := fun e=>inR
        (mem_sdiff.mpr ⟨(cutoff_prefix Y) ▸ DyadicMass.mem_primesBelow.mpr ⟨pr,e⟩,out⟩)
      have logbound := (Real.le_logb_iff_rpow_le (by norm_num : (1:ℝ)<2) (Nat.cast_pos.mpr pr.pos)).mpr (le_of_not_gt big)
      have h : (Y:ℝ)≤score p := by unfold score; linarith
      simp [f,max_eq_left (sub_nonpos.mpr h)]
  rw [eq]
  have bound := sum_le_sum_of_subset_of_nonneg (s:=P.filter (·∈R)) (t:=R)
    (fun x h=>(mem_filter.mp h).2) (fun p _ _=>fe p)
  apply bound.trans
  unfold markRange
  rw [mul_sum]
  apply sum_le_sum; intro p _
  dsimp [f,z]; apply le_of_eq
  have yp : 0<(Y:ℝ) := Nat.cast_pos.mpr hy
  field_simp

def markFee (Y v l : ℕ) :=
  pmul (DyadicPrimeMass.weightedUpper S (v-1) v Y) (S+l)

private theorem scoredMark (v p : ℕ) (hv : 15≤v) (hp : p∈blockPrimes v) : Scored p v := by
  obtain ⟨_,l,u⟩:=mem_block.mp hp
  refine ⟨?_,u.le⟩
  calc
    _ ≤ (2:ℕ)^((v-1)*15) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = (2^(v-1))^15 := pow_mul ..
    _ ≤ (p^4)^15 := Nat.pow_le_pow_left l _
    _ = _ := (pow_mul ..).symm

theorem quarter_mark (theta : DyadicPrimeMass.Theta4) {n z Y v K : ℕ} {w : Pair}
    (hn : 0<n) (cut : 26≤69*(v-1)/400) (hy : v≤Y) (live : v<K)
    (state : TrueWord n (prefixPrimes z) K w) :
    (S:ℝ)*markRange n z Y (v-1) v ≤ (markFee Y v (digit (lane w true) v):ℝ)*(n*V (prefixPrimes z)) := by
  obtain ⟨a, rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : v≠0)
  let v:=a+1
  let l:=digit (lane w true) v
  let s:=((n:ℝ)*V (prefixPrimes z)) 
  let f := fun (p:ℕ)=>(1-Real.log p/Real.log (DyadicPrimeMass.boundary Y))/p
  have np := Nat.cast_pos (α:=ℝ) |>.mpr hn
  have yp : 0<(Y:ℝ) := Nat.cast_pos.mpr (by omega)
  have vp := V_pos (B:=prefixPrimes z) (fun p hp=>(mem_prefix.mp hp).1)
  have sp : 0<s := mul_pos np vp
  have qp : 0<(S:ℝ) := by norm_num [S]
  have lg := Real.log_pos (by norm_num : (1:ℝ)<2)
  have model := DyadicPrimeMass.rounded_weighted theta (by decide : 0<S) (a:=a) (b:=a+1) (by omega) (by omega)
    (by simpa only [Nat.succ_sub_one] using cut) hy
  rw [←block_eq_dyadic (by omega : 4<a)] at model
  change (S:ℝ)*(∑p∈blockPrimes v,f p)≤_ at model
  have one (p : ℕ) (hp : p∈blockPrimes v) :
      (max 0 ((Y:ℝ)-score p)/(Y:ℝ))*raw n p (prefixPrimes z) ≤ f p*((1+(l:ℝ)/S)*s) := by
    have pp := Nat.cast_pos (α:=ℝ) |>.mpr (mem_block.mp hp).1.pos
    have sv := (member_score (by dsimp [v]; omega : 15≤v) hp).2
    have sm : score p≤Y := sv.trans (Nat.cast_le.mpr hy)
    have wgt : max 0 ((Y:ℝ)-score p)/(Y:ℝ)=1-Real.log p/Real.log (DyadicPrimeMass.boundary Y) := by
      rw [max_eq_right (sub_nonneg.mpr sm),DyadicPrimeMass.boundary_log,score,Real.logb]
      field_simp
    have uv := (state p v (mem_block.mp hp).1.pos (scoredMark v p (by dsimp [v]; omega) hp) live).2
    change T n p (prefixPrimes z)/V (prefixPrimes z)-1≤(l:ℝ)/S at uv
    have linear := (div_le_iff₀ vp).mp (show T n p (prefixPrimes z)/V (prefixPrimes z)≤1+(l:ℝ)/S by linarith only [uv])
    unfold T at linear
    have val : raw n p (prefixPrimes z)≤((1+(l:ℝ)/S)*s)/p := by
      apply (le_div_iff₀ pp).mpr
      have mul := mul_le_mul_of_nonneg_right linear np.le
      dsimp [s]; field_simp [np.ne',qp.ne'] at mul ⊢
      linarith only [mul]
    have mult := mul_le_mul_of_nonneg_left val (div_nonneg (le_max_left 0 ((Y:ℝ)-score p)) yp.le)
    rw [wgt] at mult ⊢
    exact mult.trans_eq (by dsimp [f]; ring)
  rw [show ((a+1)-1)=a by omega]
  change (S:ℝ)*(∑p∈blockPrimes v,_)≤_
  have ab := mul_le_mul_of_nonneg_left (sum_le_sum one) qp.le
  rw [←sum_mul] at ab
  have scaled := mul_le_mul_of_nonneg_right model (by positivity : 0≤(1+(l:ℝ)/S)*s)
  calc
    _ ≤ _ := ab
    _ = ((S:ℝ)*(∑p∈blockPrimes v,f p))*((1+(l:ℝ)/S)*s) := by ring
    _ ≤ _ := scaled
    _ ≤ _ := by
      have nat := pmul_upper (DyadicPrimeMass.weightedUpper S a (a+1) Y) (S+l)
      have real := Rat.cast_le (K:=ℝ) |>.mpr nat
      push_cast at real
      have f0 : (DyadicPrimeMass.weightedUpper S a (a+1) Y:ℝ)*(1+(l:ℝ)/S) ≤
          pmul (DyadicPrimeMass.weightedUpper S a (a+1) Y) (S+l) := by
        field_simp [qp.ne'] at real ⊢
        linarith only [real]
      rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right f0 sp.le

end LegendreP2.DyadicBlockMachine
