import LegendreP2.JointWeightedSquare
import LegendreP2.PrimeSquareDensity.Loss
import Mathlib.Algebra.Order.Field.GeomSum

namespace OppermannP2.DoubleWheel

open Finset
open LegendreP2.Greaves (score score_mono)
open LegendreP2.Joint (squareWeight)
open LegendreP2.PrimeSquareDensity (allowance smallPrimes largeSquares large_card)
open scoped Classical

noncomputable section

set_option Elab.async false
set_option maxRecDepth 10000

private theorem residue_card {a H d r : ℕ} (positive : 0<d)
    (S : Finset ℕ) (window : ∀ m ∈ S, a < m ∧ m ≤ a + H)
    (same : ∀ m∈S, m%d=r) :
    (S.card:ℝ) ≤ H/d+1 := by
  by_cases nonempty : S.Nonempty
  · let low := S.min' nonempty
    let high := S.max' nonempty
    have lowMem : low∈S := min'_mem _ _
    have highMem : high∈S := max'_mem _ _
    have lower (m : ℕ) (hm : m∈S) : low/d ≤ m/d :=
      Nat.div_le_div_right (min'_le S _ hm)
    have upper (m : ℕ) (hm : m∈S) : m/d ≤ high/d :=
      Nat.div_le_div_right (le_max' S _ hm)
    have covered : S.card ≤ (Icc (low/d) (high/d)).card := by
      apply card_le_card_of_injOn (fun m => m/d)
      · intro m hm
        exact mem_Icc.mpr ⟨lower m hm,upper m hm⟩
      · intro m hm p hp eq
        have one := Nat.mod_add_div m d
        have two := Nat.mod_add_div p d
        change m/d=p/d at eq
        rw [same m hm, eq] at one
        rw [same p hp] at two
        exact one.symm.trans two
    have smallQuot := lower high highMem
    rw [Nat.card_Icc] at covered
    have size : (S.card:ℝ) ≤ (((high/d:ℕ):ℝ)+1-((low/d:ℕ):ℝ)) := by
      have nn : low/d ≤ high/d+1 := by omega
      have cast : (S.card:ℝ) ≤ ((high/d+1-low/d:ℕ):ℝ) := by exact_mod_cast covered
      simpa only [Nat.cast_sub nn,Nat.cast_add,Nat.cast_one] using cast
    have hGap : (high:ℝ)-(low:ℝ) ≤ H := by
      have hlow := (window low lowMem).1
      have hhigh := (window high highMem).2
      have order : low ≤ high := min'_le S high highMem
      have cast : ((high-low:ℕ):ℝ) ≤ H := by exact_mod_cast (show high-low ≤ H by omega)
      simpa only [Nat.cast_sub order] using cast
    have hl := Nat.mod_add_div low d
    have hh := Nat.mod_add_div high d
    rw [same low lowMem] at hl
    rw [same high highMem] at hh
    have hl' : (r:ℝ)+d*(low/d:ℕ)=low := by exact_mod_cast hl
    have hh' : (r:ℝ)+d*(high/d:ℕ)=high := by exact_mod_cast hh
    have dpos : (0:ℝ)<d := by exact_mod_cast positive
    apply size.trans
    rw [show ((high/d:ℕ):ℝ)+1-(low/d:ℕ)=(((high/d:ℕ):ℝ)-(low/d:ℕ))+1 by ring]
    gcongr
    apply (le_div_iff₀ dpos).mpr
    nlinarith only [hGap,hl',hh']
  · rw [not_nonempty_iff_eq_empty.mp nonempty,card_empty,Nat.cast_zero]
    positivity

private theorem coprime_remainder {m W : ℕ} (h : m.Coprime W) : (m%W).Coprime W := by
  show (m%W).gcd W=1
  rw [← Nat.gcd_rec, Nat.gcd_comm]
  exact h

def residues (W : ℕ) : Finset ℕ := (range W).filter (Nat.Coprime · W)

theorem square_count {a H W p : ℕ} (hW : 0<W) (hp : 0<p)
    (S : Finset ℕ) (window : ∀ m ∈ S, a < m ∧ m ≤ a + H)
    (coprime : ∀ m ∈ S, m.Coprime W) :
    ((S.filter fun m => p^2 ∣ m).card:ℝ) ≤
      ((residues W).card:ℝ)*((H:ℝ)/(W*(p:ℝ)^2)+1) := by
  let targets := S.filter fun m => p^2 ∣ m
  let faces := fun r => targets.filter fun m => (m/(p^2))%W=r
  have covered : targets ⊆ (residues W).biUnion faces := by
    intro m hm
    have orig := (mem_filter.mp hm).1
    have dvd := (mem_filter.mp hm).2
    have residue : (m/(p^2))%W∈residues W := by
      apply mem_filter.mpr
      refine ⟨mem_range.mpr (Nat.mod_lt _ hW),?_⟩
      have pt : (m/(p^2)).Coprime W :=
        (coprime m orig).of_dvd_left ⟨p^2,(Nat.div_mul_cancel dvd).symm⟩
      exact coprime_remainder pt
    exact mem_biUnion.mpr ⟨_,residue,mem_filter.mpr ⟨hm,rfl⟩⟩
  have hS (r m : ℕ) (hm : m∈faces r) : m∈S :=
    (mem_filter.mp (mem_filter.mp hm).1).1
  have per (r : ℕ) : ((faces r).card:ℝ) ≤ (H:ℝ)/(W*(p:ℝ)^2)+1 := by
    have crt (m : ℕ) (hm : m∈faces r) : m%(W*p^2)=p^2*r := by
      have e1 := (mem_filter.mp hm).2
      have div := (mem_filter.mp (mem_filter.mp hm).1).2
      calc
        _ = (p^2*(m/(p^2)))%(p^2*W) := by rw [Nat.mul_div_cancel' div,Nat.mul_comm (p^2) W]
        _ = p^2*r := by rw [Nat.mul_mod_mul_left,e1]
    have lt := residue_card (d:=W*p^2) (r:=p^2*r) (Nat.mul_pos hW (pow_pos hp 2)) (faces r)
      (fun m hm => window m (hS r m hm)) crt
    exact_mod_cast lt
  have count : targets.card ≤ ∑ r∈residues W,(faces r).card :=
    (card_le_card covered).trans card_biUnion_le
  calc
    _ ≤ ∑ r∈residues W,((faces r).card:ℝ) := by exact_mod_cast count
    _ ≤ ∑ _r∈residues W,((H:ℝ)/(W*(p:ℝ)^2)+1) := sum_le_sum (fun r _ => per r)
    _ = _ := by simp [sum_const,nsmul_eq_mul,mul_add]

theorem reciprocal_residue {W : ℕ} (hW : 0<W) (S : Finset ℕ) (r x : ℕ)
    (cutoff : W<x) (lower : ∀ m ∈ S, x ≤ m) (same : ∀ m ∈ S, m % W = r) :
    (∑ m∈S,1/(m:ℝ)^2) ≤ 1/((W:ℝ)*((x:ℝ)-W)) := by
  induction S using Finset.strongInductionOn generalizing x with
  | _ S ih =>
    by_cases hs : S.Nonempty
    · let m := S.min' hs
      have hm : m∈S := min'_mem _ _
      have hx := lower m hm
      have rest (p : ℕ) (hp : p∈S.erase m) : m+W≤p := by
        have hp' := mem_of_mem_erase hp
        have lt : m<p := lt_of_le_of_ne (min'_le S p hp') (ne_of_mem_erase hp).symm
        have mEq := Nat.mod_add_div m W
        have pEq := Nat.mod_add_div p W
        rw [same m hm] at mEq
        rw [same p hp'] at pEq
        have quot : m/W<p/W := by
          by_contra! contra
          have := Nat.mul_le_mul_left W contra
          omega
        have gap := Nat.mul_le_mul_left W (Nat.succ_le_of_lt quot)
        rw [Nat.mul_succ] at gap
        omega
      have castPos : (0:ℝ)<W := by exact_mod_cast hW
      have castLess : (W:ℝ) < m := by exact_mod_cast cutoff.trans_le hx
      have mPos : (0:ℝ) < m := castPos.trans castLess
      have later := ih _ (erase_ssubset hm) (m+W) (by omega) rest
        (fun p hp => same p (mem_of_mem_erase hp))
      rw [Nat.cast_add,add_sub_cancel_right] at later
      have step : 1/(m:ℝ)^2+1/((W:ℝ)*(m:ℝ)) ≤ 1/((W:ℝ)*((m:ℝ)-W)) := by
        have pos : 0<(m:ℝ)-W := sub_pos.mpr castLess
        field_simp
        nlinarith
      have xPos : (W:ℝ) < x := by exact_mod_cast cutoff
      rw [← sum_erase_add _ _ hm, add_comm]
      calc
        _ ≤ 1/(m:ℝ)^2+1/((W:ℝ)*(m:ℝ)) := add_le_add le_rfl later
        _ ≤ 1/((W:ℝ)*((m:ℝ)-W)) := step
        _ ≤ _ := one_div_le_one_div_of_le (mul_pos castPos (sub_pos.mpr xPos))
          (mul_le_mul_of_nonneg_left (sub_le_sub_right (by exact_mod_cast hx) _) castPos.le)
    · rw [not_nonempty_iff_eq_empty.mp hs,sum_empty]
      have cutR : (W:ℝ) ≤ x := by exact_mod_cast cutoff.le
      exact div_nonneg zero_le_one (mul_nonneg (by positivity) (sub_nonneg.mpr cutR))

theorem reciprocal_count {W x : ℕ} (hW : 0<W) (hx : W<x)
    (S : Finset ℕ) (lower : ∀ m ∈ S, x ≤ m) (coprime : ∀ m∈S,m.Coprime W) :
    (∑ m∈S,1/(m:ℝ)^2) ≤ ((residues W).card:ℝ)/((W:ℝ)*((x:ℝ)-W)) := by
  let faces := fun r => S.filter fun m => m%W=r
  have covered : S ⊆ (residues W).biUnion faces := by
    intro m hm
    have pm : m%W∈residues W := mem_filter.mpr
      ⟨mem_range.mpr (Nat.mod_lt _ hW),coprime_remainder (coprime m hm)⟩
    exact mem_biUnion.mpr ⟨m%W,pm,mem_filter.mpr ⟨hm,rfl⟩⟩
  have disjoint : Set.PairwiseDisjoint (↑(residues W):Set ℕ) faces := by
    intro i _ j _ different
    rw [Function.onFun,Finset.disjoint_left]
    intro m hi hj
    exact different ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)
  calc
    _ ≤ ∑ m∈(residues W).biUnion faces,1/(m:ℝ)^2 :=
      sum_le_sum_of_subset_of_nonneg covered (fun _ _ _ => by positivity)
    _ = ∑ r∈residues W,∑ m∈faces r,1/(m:ℝ)^2 := sum_biUnion disjoint
    _ ≤ ∑ _r∈residues W,1/((W:ℝ)*((x:ℝ)-W)) :=
      sum_le_sum (fun r _ => reciprocal_residue hW (faces r) r x hx
        (fun m hm => lower m (mem_filter.mp hm).1) (fun m hm => (mem_filter.mp hm).2))
    _ = _ := by simp [sum_const,nsmul_eq_mul,div_eq_mul_inv]

theorem residues210 : (residues 210).card=48 := by decide +kernel

private theorem geometric_one {b K : ℕ} :
    (∑ j ∈ Ico (b+1) K, 1/(2:ℝ)^j) ≤ 1/(2:ℝ)^b := by
  calc
    _ = ∑ j ∈ Ico (b+1) K, ((2:ℝ)⁻¹)^j := by simp only [one_div, inv_pow]
    _ ≤ ((2:ℝ)⁻¹)^(b+1) / (1 - (2:ℝ)⁻¹) :=
      geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)
    _ = _ := by rw [pow_succ, inv_pow]; ring

private theorem score_pow_two (b : ℕ) : score ((2:ℝ)^b) = 128 * b := by
  simp [score, Real.logb_pow]

theorem weighted_prime_wheel {J Y : ℝ} (trim : J-2*Y=800) (T : ℕ) :
    (∑ p ∈ smallPrimes 5793 T, squareWeight J Y (score p)/(p:ℝ)^2) ≤
      (48:ℝ)/210*(864/(5793-210)+256/(8192-210)) := by
  let S := smallPrimes 5793 T
  let K := max 13 (S.sup Nat.log2+1)
  let inds := Ico 13 K
  let P (j : ℕ) := S.filter fun p => 2^j ≤ p
  let v (p : ℕ) := 1/(p:ℝ)^2
  let ρ : ℝ := 48/210
  have rho : 0 ≤ ρ := by norm_num [ρ]
  have main (p : ℕ) (hp : p∈S) : p.Prime ∧ 5793≤p := by
    obtain ⟨_,prime,low⟩ := mem_filter.mp hp
    exact ⟨prime,by exact_mod_cast low⟩
  have cop (p : ℕ) (hp : p∈S) : p.Coprime 210 := by
    apply Nat.coprime_of_dvd
    intro r prime rd bad
    have eq : r=p := (Nat.prime_dvd_prime_iff_eq prime (main p hp).1).mp rd
    have small := Nat.le_of_dvd (by decide : 0<210) bad
    have large := (main p hp).2
    omega
  have base : (∑ p∈S, v p) ≤ ρ/(5793-210) := by
    have actual := reciprocal_count (W:=210) (x:=5793) (by decide) (by decide) S
      (fun p hp => (main p hp).2) cop
    unfold ρ
    rw [residues210] at actual
    simpa only [Nat.cast_ofNat,div_div] using actual
  have tail (j : ℕ) (hj : j∈inds) :
      (∑ p∈P j, v p) ≤ (ρ*(8192/7982))*(1/(2:ℝ)^j) := by
    have e : 13 ≤ j := (mem_Ico.mp hj).1
    have height : 8192 ≤ (2:ℕ)^j :=
      Nat.pow_le_pow_right (by decide : (2:ℕ)>0) e
    have hh : (8192:ℝ) ≤ (2:ℝ)^j := by exact_mod_cast height
    have enough : 210 < (2:ℕ)^j := (by decide : 210<8192).trans_le height
    have bound := reciprocal_count (W:=210) (x:=2^j) (by decide) enough (P j)
      (fun _ h => (mem_filter.mp h).2) (fun p hp => cop p (mem_filter.mp hp).1)
    rw [residues210] at bound
    have first : (∑ p∈P j, v p) ≤ ρ/((2:ℝ)^j-210) := by
      unfold ρ
      simpa only [Nat.cast_ofNat,Nat.cast_pow,div_div] using bound
    have positive : (0:ℝ) < (2:ℝ)^j-210 := by linarith
    have all : 1/((2:ℝ)^j-210) ≤ (8192/7982)*(1/(2:ℝ)^j) := by
      field_simp
      linarith
    exact first.trans (by
      simpa only [div_eq_mul_inv,mul_assoc,one_mul] using mul_le_mul_of_nonneg_left all rho)
  have posV (p : ℕ) : 0 ≤ v p := by positivity
  have bin (p : ℕ) (hp : p∈S) :
      squareWeight J Y (score p) ≤ 864+128*∑ j∈inds, if 2^j≤p then (1:ℝ) else 0 := by
    have nz := (main p hp).1.ne_zero
    have low : 12 ≤ p.log2 := (Nat.le_log2 nz).mpr ((by decide : 2^12≤5793).trans (main p hp).2)
    have top : p.log2+1 ≤ K := (Nat.succ_le_succ (le_sup (f:=Nat.log2) hp)).trans (le_max_right ..)
    have filt : inds.filter (fun j => 2^j ≤ p) = Ico 13 (p.log2+1) := by
      ext j
      simp only [inds,mem_filter,mem_Ico,←Nat.le_log2 nz]
      omega
    rw [←sum_filter,filt,sum_const,nsmul_eq_mul,Nat.card_Ico,Nat.cast_sub (show 13≤p.log2+1 by omega)]
    have lowerCast : (12:ℝ)≤p.log2 := by exact_mod_cast low
    have scoreUpper : score p ≤ 128*((p.log2:ℝ)+1) := by
      have edge : p≤2^(p.log2+1) := by
        by_contra! missing
        have impossible := (Nat.le_log2 nz).mpr missing.le
        omega
      have upper := score_mono (x:=(p:ℝ)) (by exact_mod_cast (main p hp).1.pos)
        (show (p:ℝ)≤(2:ℝ)^(p.log2+1) by exact_mod_cast edge)
      rw [score_pow_two] at upper
      push_cast at upper
      exact upper
    unfold squareWeight
    push_cast
    refine max_le (by linarith only [lowerCast]) ((min_le_right _ _).trans ?_)
    linarith only [trim,scoreUpper]
  have geom : (∑ j∈inds,(1/(2:ℝ)^j)) ≤ 1/(2:ℝ)^12 :=
    geometric_one (b:=12) (K:=K)
  have tails : (∑ j∈inds,∑ p∈P j,v p) ≤ ρ*(2/7982) := by
    calc
      _ ≤ ∑ j∈inds,(ρ*(8192/7982))*(1/(2:ℝ)^j) := sum_le_sum tail
      _ = (ρ*(8192/7982))*(∑ j∈inds,1/(2:ℝ)^j) := by rw [mul_sum]
      _ ≤ (ρ*(8192/7982))*(1/(2:ℝ)^12) :=
        mul_le_mul_of_nonneg_left geom (mul_nonneg rho (by norm_num))
      _ = _ := by ring
  have swap : (∑ j∈inds,∑ p∈P j,v p) = ∑ p∈S,∑ j∈inds,if 2^j≤p then v p else 0 := by
    simp only [P,sum_filter]
    rw [sum_comm]
  calc
    _ ≤ ∑ p∈S,(864+128*∑ j∈inds,if 2^j≤p then (1:ℝ) else 0)/(p:ℝ)^2 :=
      sum_le_sum fun p hp => div_le_div_of_nonneg_right (bin p hp) (by positivity)
    _ = 864*(∑ p∈S,v p)+128*(∑ j∈inds,∑ p∈P j,v p) := by
      rw [swap,mul_sum,mul_sum,←sum_add_distrib]
      apply sum_congr rfl
      intro p _
      rw [div_eq_mul_inv,add_mul,mul_assoc,Finset.sum_mul]
      simp only [v,one_div]
      congr 2
      apply sum_congr rfl
      intro j _
      split <;> simp_all only [one_mul,zero_mul,v]
    _ ≤ 864*(ρ/(5793-210))+128*(ρ*(2/7982)) :=
      add_le_add (mul_le_mul_of_nonneg_left base (by norm_num)) (mul_le_mul_of_nonneg_left tails (by norm_num))
    _ = _ := by unfold ρ; ring

theorem allowance_wheel {n a H T W : ℕ} (hW : 0<W) (cube : n^2+2*n<(T+1)^3) (S : Finset ℕ)
    (inside : ∀ m ∈ S, n^2 < m ∧ m<(n+1)^2)
    (window : ∀ m ∈ S, a < m ∧ m≤a+H)
    (coprime : ∀ m ∈ S, m.Coprime W)
    (z : ℝ) (weight : ℕ → ℝ) {M : ℝ}
    (hM : 0≤M) (hw : ∀ p ∈ smallPrimes z T, 0≤weight p ∧ weight p≤M) :
    ∑ m∈S,allowance S z T weight M m ≤
      (((residues W).card:ℝ)/W)*H*(∑ p∈smallPrimes z T,weight p/(p:ℝ)^2) +
        (((residues W).card:ℝ)+1)*M*T := by
  let P := smallPrimes z T
  let L := largeSquares S T
  let φ : ℝ := (residues W).card
  have phi : 0 ≤ φ := by positivity
  have fil : S.filter (· ∈ L) = L := by ext m; simp [L, largeSquares]
  have large : (∑ m∈S, if m∈L then M else 0) ≤ M*T := by
    rw [←sum_filter,fil,sum_const,nsmul_eq_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast large_card cube S inside) hM
  have weights : (∑ p∈P,weight p) ≤ M*T := by
    have lim : P.card≤T := (card_le_card (filter_subset _ _)).trans_eq (by simp)
    calc
      _ ≤ ∑ _∈P,M := sum_le_sum fun p hp => (hw p hp).2
      _ = M*P.card := by simp [mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast lim) hM
  have WW : (W:ℝ) ≠ 0 := by exact_mod_cast hW.ne'
  have small : (∑ m∈S,∑ p∈P,if p^2 ∣ m then weight p else 0) ≤
      φ/(W:ℝ)*H*(∑ p∈P,weight p/(p:ℝ)^2)+φ*(M*T) := by
    rw [sum_comm]
    calc
      _ ≤ ∑ p∈P,weight p*(φ*((H:ℝ)/(W*(p:ℝ)^2)+1)) := by
        apply sum_le_sum
        intro p hp
        have prime := (mem_filter.mp hp).2.1
        rw [←sum_filter,sum_const,nsmul_eq_mul,mul_comm]
        exact mul_le_mul_of_nonneg_left (square_count hW prime.pos S window coprime) (hw p hp).1
      _ = (φ/(W:ℝ)*H)*(∑ p∈P,weight p/(p:ℝ)^2)+φ*(∑ p∈P,weight p) := by
        rw [mul_sum,mul_sum,←sum_add_distrib]
        apply sum_congr rfl
        intro p hp
        have prime := (mem_filter.mp hp).2.1
        have pPos : (p:ℝ)≠0 := by exact_mod_cast prime.ne_zero
        field_simp
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left weights phi)
  unfold allowance
  rw [sum_add_distrib]
  change (∑ m∈S,if m∈L then M else 0)+
    (∑ m∈S,∑ p∈P,if p^2 ∣ m then weight p else 0) ≤ _
  have combined := add_le_add large small
  dsimp only [P,φ] at combined
  linarith only [combined]

def factor210 : ℝ := 88807424/9098382475

/-- The whole actual prime-square allowance for a 5793-rough interval, with the
small-divisor and cofactor filters both imposed modulo 210. -/
theorem real_square_wheel {n a H T : ℕ} {J Y : ℝ} (trim : J-2*Y=800) (lam : 0≤3*Y-J)
    (cube : n^2+2*n<(T+1)^3) (S : Finset ℕ)
    (inside : ∀ m ∈ S, n^2 < m ∧ m<(n+1)^2)
    (window : ∀ m ∈ S, a < m ∧ m≤a+H)
    (rough : ∀ m ∈ S, ∀ p : ℕ, p.Prime → p∣m → 5793≤p) :
    ∑ m∈S,allowance S 5793 T (fun p => 2*squareWeight J Y (score p)) (2*(3*Y-J)) m ≤
      2*H*factor210+98*(3*Y-J)*T := by
  let w := fun p : ℕ => 2*squareWeight J Y (score p)
  have coprime (m : ℕ) (hm : m∈S) : m.Coprime 210 := by
    apply Nat.coprime_of_dvd
    intro p pr pd pw
    have small := Nat.le_of_dvd (by decide : 0<210) pw
    have large := rough m hm p pr pd
    omega
  have weights (p : ℕ) (_ : p ∈ smallPrimes 5793 T) : 0≤w p ∧ w p≤2*(3*Y-J) := by
    dsimp only [w]
    unfold squareWeight
    have lo : 0 ≤ max 0 (min (3*Y-J) (2*Y-J+score p)) := le_max_left _ _
    have hi : max 0 (min (3*Y-J) (2*Y-J+score p))≤3*Y-J :=
      max_le lam (min_le_left _ _)
    constructor <;> linarith only [lo,hi]
  have wheel := allowance_wheel (W:=210) (by decide) cube S inside window coprime 5793 w
    (mul_nonneg (by norm_num : (0:ℝ)≤2) lam) weights
  rw [residues210,Nat.cast_ofNat] at wheel
  have twice : (∑ p ∈ smallPrimes 5793 T,w p/(p:ℝ)^2) =
      2*(∑ p ∈ smallPrimes 5793 T,squareWeight J Y (score p)/(p:ℝ)^2) := by
    rw [mul_sum]
    exact sum_congr rfl fun p _ => by dsimp [w]; ring
  rw [twice] at wheel
  let b : ℝ := 48/210*(864/(5793-210)+256/(8192-210))
  have fact := mul_le_mul_of_nonneg_left (weighted_prime_wheel trim T) (by norm_num : (0:ℝ)≤2)
  have main := mul_le_mul_of_nonneg_left fact (by positivity : (0:ℝ)≤48/210*(H:ℝ))
  refine wheel.trans ?_
  calc
    _ ≤ (48:ℝ)/210*H*(2*b)+(48+1)*(2*(3*Y-J))*T := add_le_add main le_rfl
    _ = _ := by unfold factor210 b; ring

theorem normalized_wheel_charge {H Y lam T : ℝ} (hH : 0<H) (hY : 0<Y)
    (hlam : lam≤Y) (hT : 0≤T) (scale : T/H ≤ 1/(2:ℝ)^50) :
    ((2:ℝ)^43)/H*(2*H*factor210+98*lam*T)/Y ≤
      2^44*factor210/Y+1 := by
  have dyad : (2:ℝ)^43*(98*(T/H)) ≤ 1 := by
    calc
      _ ≤ (2:ℝ)^43*(98*(1/(2:ℝ)^50)) := by gcongr
      _ = 49/64 := by norm_num
      _ ≤ _ := by norm_num
  have ep : ((2:ℝ)^43)/H*(98*lam*T)/Y ≤ 1 := by
    have frac : lam/Y≤1 := (div_le_one hY).mpr hlam
    have nonnegative : 0≤ (2:ℝ)^43*(98*(T/H)) := by positivity
    calc
      _ = (2:ℝ)^43*(98*(T/H))*(lam/Y) := by ring
      _ ≤ _ := (mul_le_of_le_one_right nonnegative frac).trans dyad
  rw [mul_add,add_div]
  have main : ((2:ℝ)^43)/H*(2*H*factor210)/Y = 2^44*factor210/Y := by
    field_simp
  rw [main]
  exact add_le_add le_rfl ep

#print axioms square_count
#print axioms reciprocal_count
#print axioms weighted_prime_wheel
#print axioms real_square_wheel
#print axioms normalized_wheel_charge

end
end OppermannP2.DoubleWheel
