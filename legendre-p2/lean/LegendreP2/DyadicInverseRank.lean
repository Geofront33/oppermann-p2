module

public import LegendreP2.DyadicSpacing
public import Mathlib.Data.Finset.Sort

@[expose] public section

namespace LegendreP2.DyadicSpacing
open Finset
noncomputable section

private def index (U : Finset ℕ) (i : ℕ) := if hi:i < U.card then U.orderEmbOfFin rfl ⟨i,hi⟩ else 0

private theorem enumerate (U : Finset ℕ) (f : ℕ→ℝ) :
    (∑x∈U,f x)=∑i∈range U.card,f (index U i) := by
  let e:=U.orderEmbOfFin (k:=U.card) rfl
  calc
    _ = ∑i:Fin U.card,f (e i) := by
      rw [←sum_image (f:=fun x=>f x) (fun _ _ _ _ hh=>e.injective hh),image_orderEmbOfFin_univ]
    _ = ∑i:Fin U.card,f (index U i) := by
      apply sum_congr rfl;intro i _;simp [index,i.isLt,e]
    _ = _ := Fin.sum_univ_eq_sum_range (fun i=>f (index U i)) U.card

private theorem increasing {U : Finset ℕ} {i j : ℕ} (lo:i < j) (hi:j < U.card) :
    index U i < index U j := by
  rw [index,dif_pos (lo.trans hi),index,dif_pos hi]
  exact (U.orderEmbOfFin rfl).strictMono lo

private theorem rank_gap (U : Finset ℕ) (i a : ℕ) (live:i+a < U.card) :
    index U i+a ≤ index U (i+a) := by
  induction a with
  | zero=>simp
  | succ a ih=>
    have last:=ih (by omega)
    have now:=increasing (U:=U) (i:=i+a) (j:=i+(a+1)) (by omega) live
    omega

private theorem difference_sum (f : ℕ→ℝ) (f0:f 0=0) (k : ℕ) :
    (∑i∈range k,∑j∈range k,if i < j then f (j-i) else 0) =
      ∑a∈range k,(k-a:ℕ)*f a := by
  induction k with
  | zero=>simp
  | succ k ih=>
    have col : (∑i∈range k,if i < k then f (k-i) else 0)=(∑i∈range k,f i)+f k := by
      have id (i : ℕ) (hi : i∈range k) : (if i < k then f (k-i) else 0)=f ((k-1-i)+1) := by
        have lt:=mem_range.mp hi;rw [if_pos lt];congr 1;omega
      rw [sum_congr rfl id,sum_range_reflect (fun j=>f (j+1)) k]
      have both := sum_range_succ' f k
      rw [sum_range_succ,f0,add_zero] at both
      exact both.symm
    have zero : (∑j∈range k,if k < j then f (j-k) else 0)=0 :=
      sum_eq_zero (fun j hj=>if_neg (not_lt.mpr (mem_range.mp hj).le))
    rw [sum_range_succ];simp_rw [sum_range_succ]
    rw [sum_add_distrib,ih,col,zero,if_neg (lt_irrefl k)]
    have step (i : ℕ) (hi : i∈range k) :
        (k+1-i:ℕ)*f i=(k-i:ℕ)*f i+f i := by
      rw [show k+1-i=k-i+1 by have e:=mem_range.mp hi;omega];push_cast;ring
    rw [sum_congr rfl step,sum_add_distrib]
    simp;ring

theorem full_negative (U : Finset ℕ) :
    (∑u∈U,∑v∈U.filter (u < ·),(Real.sqrt ((v-u:ℕ):ℝ))⁻¹) ≤ (4/3:ℝ)*U.card*Real.sqrt U.card := by
  let k:=U.card
  let e:=index U
  let f (a : ℕ):ℝ:=(Real.sqrt (a:ℝ))⁻¹
  have upper (i : ℕ) (hi : i∈range k) (j : ℕ) (hj : j∈range k) :
      (if e i < e j then f (e j-e i) else 0) ≤ if i < j then f (j-i) else 0 := by
    by_cases lt:i < j
    · have egt:=increasing (U:=U) lt (mem_range.mp hj)
      rw [if_pos lt,if_pos egt]
      have rg:=rank_gap U i (j-i) (by have b:=mem_range.mp hj;dsimp [k] at b;omega)
      rw [show i+(j-i)=j by omega] at rg
      apply inv_anti₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega)))
      apply Real.sqrt_le_sqrt;exact_mod_cast (by dsimp [e];omega : j-i ≤ e j-e i)
    · have ord :=le_of_not_gt lt
      have nol : ¬e i < e j := by
        rcases lt_or_eq_of_le ord with a|rfl
        · exact (increasing (U:=U) a (mem_range.mp hi)).not_gt
        · exact lt_irrefl _
      rw [if_neg lt,if_neg nol]
  have transfer : (∑u∈U,∑v∈U.filter (u < ·),f (v-u)) ≤ ∑a∈range k,(k-a:ℕ)*f a := by
    simp_rw [sum_filter]
    rw [enumerate U]
    simp_rw [enumerate U (fun v=>if _ < v then f _ else 0)]
    rw [←difference_sum f (by simp [f]) k]
    exact sum_le_sum (fun i hi=>sum_le_sum (upper i hi))
  by_cases h:k=0
  · have em:U=∅:=card_eq_zero.mp h;simp [em]
  have kp:0 < (k:ℝ):=Nat.cast_pos.mpr (by omega)
  let B:=range k
  have setEq : gaps B 0 k=Ico 1 k := by
    apply filter_true_of_mem;intro v hv;simpa [B] using (mem_Ico.mp hv).2
  have bound:=(ordinary (by omega : 1 ≤ k) B 0).2
  rw [setEq] at bound
  have each (v : ℕ) (mem:v∈Ico 1 k) : (k-v:ℕ)*f v=(k:ℝ)*negative k v := by
    rw [Nat.cast_sub (mem_Ico.mp mem).2.le,negative];dsimp [f];field_simp
  have limit : (∑a∈range k,(k-a:ℕ)*f a) ≤ (4/3:ℝ)*k*Real.sqrt k := by
    rw [←sum_range_add_sum_Ico (fun a=>(k-a:ℕ)*f a) (by omega : 1 ≤ k)]
    simp only [sum_range_one,Nat.sub_zero,show f 0=0 by simp [f],mul_zero,zero_add]
    rw [sum_congr rfl each,←mul_sum]
    linarith only [mul_le_mul_of_nonneg_left bound kp.le]
  exact transfer.trans limit

end
end LegendreP2.DyadicSpacing
