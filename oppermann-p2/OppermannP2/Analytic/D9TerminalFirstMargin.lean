import OppermannP2.Analytic.D9TerminalFirstCreditReadout
import OppermannP2.Analytic.D9TerminalHarmonic742
import OppermannP2.D9Margin

/-! Assemble the first terminal D9 band's checked physical and marked contributions. -/

namespace OppermannP2.D9TerminalFirst

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (Bounds scale halfTableVolume quarterPrefix)
open HalfTable.Packed (expandQuarter)
open HalfTable.Packed.HighD3TerminalSeed (output table_sound)
open DyadicPrimeMass (boundary)
open BrunBudget (value)
open HighMarkedRosser (upperModuli weight)
open BrunMarkedAdapter (sieveSign)
open private window_x from OppermannP2.DyadicBandNoPairs

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 18000

private theorem refund_mono {j J : ℝ} (cap : j ≤ J) (Y : ℝ) (m : ℕ) :
    refund j Y m ≤ refund J Y m := by
  unfold refund
  cases m.primeFactorsList.dedup with
  | nil => exact le_rfl
  | cons p qs =>
    induction qs with
    | nil => exact le_rfl
    | cons q qs ih =>
      simp only [List.map_cons,List.sum_cons]
      exact add_le_add (max_le_max_left _ (by linarith only [cap])) ih

theorem fixed_refund {n A h : ℕ} (nh : 2^48 ≤ n) (ha : 1 ≤ A) (first : 1837 ≤ h)
    (height : 2^7348 ≤ ((n+1)^2-1)^4) :
    (creditWord 1837:ℝ)*3626*halfTableVolume n 742 ≤
    (scale:ℝ)*∑ m∈halfSupport n A (boundary 742), halfTent n A m * refund ((4*(h+1):ℕ):ℝ) 3626 m := by
  have b := mesh_sound (h:=1837) nh ha (by decide) (by decide) height
  rw [credit_eq (by decide : 1837<1860)] at b
  apply b.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sum_le_sum
  intro m _
  have hJ : ((4*(1837+1):ℕ):ℝ) ≤ ((4*(h+1):ℕ):ℝ) := by
    exact_mod_cast (show 4*(1837+1) ≤ 4*(h+1) by omega)
  exact mul_le_mul_of_nonneg_left (refund_mono hJ 3626 m) (le_max_left _ _)

theorem holdsAt_of_readouts {n h harmonic spatialTotal : ℕ} (first : 1837 ≤ h) (last : h < 1860)
    (lo : 2^h ≤ (n+1)^2-1) (hi : (n+1)^2-1 < 2^(h+1))
    (spatial : ℕ → ℕ)
    (rect : ∀ A ∈ ({n^2,n*(n+1)} : Finset ℕ), ∀ i∈Ico 185 886,
      |halfTentRectangle n A (upperModuli 742 (level i))
        (FinePrimeMass.block (markedBitLo 742 i) (markedBitHi 3626 i)) sieveSign (weight 3626)| ≤
        value (spatial i)*halfTableVolume n 742)
    (harmonicBound : (∑ i∈Ico 185 886,harmonicWordFrom snapshot i) ≤ harmonic)
    (spatialBound : (∑ i∈Ico 185 886,spatial i) ≤ spatialTotal)
    (positive : (0:ℤ) < ((roughWord h*initialWord (4*(h+1)) 3626/scale:ℕ):ℤ) -
      ((harmonic+spatialTotal+topWord h:ℕ):ℤ) - dyadicSquareDebit (4*h) 742 scale+creditWord 1837) :
    HoldsAt n := by
  have large : (2:ℕ)^48 ≤ n := by
    apply ((Nat.le_sqrt'.mpr ?_).trans ((binary_height_start_iff n h).mp lo))
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hn : 1999 ≤ n := (by decide : 1999 ≤ 2^48).trans large
  have raw : 2^(4*h) ≤ ((n+1)^2-1)^4 := (quarter_score_le_iff _ h).mpr lo
  have lower : (2:ℕ)^(4*h) ≤ (n^2+2*n)^4 := by rwa [←window_x]
  have upper : (n^2+2*n)^4 ≤ (2:ℕ)^(4*(h+1)) := by
    rw [←window_x,Nat.mul_comm 4 (h+1),pow_mul]
    exact Nat.pow_le_pow_left hi.le 4
  have lefts : ∀ A ∈ ({n^2,n*(n+1)} : Finset ℕ), 1 ≤ A := by
    intro A mem
    have npos : 0 < n := by omega
    simp only [mem_insert,mem_singleton] at mem
    rcases mem with rfl|rfl
    · exact show 0 < n^2 by positivity
    · exact show 0 < n*(n+1) by positivity
  have tables (A : ℕ) : Bounds (offset h) n A 28913 (quarterPrefix 742) (expandQuarter output) :=
    table_sound (n:=n) (A:=A) (a:=4*h) large (by omega) raw
  have live : offset h+4*3626 < 28913 := by unfold offset; omega
  let price (i : ℕ) := if i<886 then harmonicWordFrom snapshot i+spatial i
    else markedBitWords (expandQuarter output) (offset h) 742 3626 i
  have theta := CompactThetaCount.theta4
  refine holdsAt_of_margin_with_upper (s:=offset h) (F:=creditWord 1837) theta hn (by decide) (by decide) lower upper
    (by omega) (by omega) (by omega) le_rfl (by omega) live price (fun A _ => tables A) ?_ ?_ ?_
  · intro A hA i member
    by_cases low : i<886
    · exact (one_mark theta (mem_Ico.mpr ⟨(mem_Icc.mp member).1,low⟩) (rect A hA i
        (mem_Ico.mpr ⟨(mem_Icc.mp member).1,low⟩))).trans_eq (by simp [price,low])
    · simpa only [price,ite_eq_right low] using markedBitWords_sound theta (by omega) (by decide)
        (by decide) member live (tables A)
  · intro A hA
    exact fixed_refund large (lefts A hA) first
      ((Nat.pow_le_pow_right (by decide) (show 7348 ≤ 4*h by omega)).trans raw)
  · have lowerTotal : (∑ i∈Ico 185 886,price i) ≤ harmonic+spatialTotal := by
      have eq : (∑ i∈Ico 185 886,price i) = ∑ i∈Ico 185 886,(harmonicWordFrom snapshot i+spatial i) :=
        sum_congr rfl (fun i hi => ite_eq_left (mem_Ico.mp hi).2)
      rw [eq,sum_add_distrib]
      exact Nat.add_le_add harmonicBound spatialBound
    have high : (∑ i∈Ico 886 907,price i) ≤ topWord h := by
      have eq : Ico 886 907 = Icc 886 906 := by ext i; simp only [mem_Ico,mem_Icc]; omega
      rw [eq]
      have convertPrice : (∑ i∈Icc 886 906,price i) =
          ∑ i∈Icc 886 906,markedBitWords (expandQuarter output) (offset h) 742 3626 i :=
        sum_congr rfl (fun i hi => ite_eq_right (not_lt_of_ge (mem_Icc.mp hi).1))
      rw [convertPrice]
      exact top_le last
    have all' : Icc (742/4) ((3626-1)/4) = Ico 185 907 := by ext i; simp only [mem_Ico,mem_Icc]; omega
    have paid : (∑ i∈Icc (742/4) ((3626-1)/4),
        min (price i) (markedBitWords (expandQuarter output) (offset h) 742 3626 i)) ≤
        harmonic+spatialTotal+topWord h := by
      apply (sum_le_sum (fun i _ => min_le_left (price i) _)).trans
      rw [all',←sum_Ico_consecutive price (by decide : 185 ≤ 886) (by decide : 886 ≤ 907)]
      exact Nat.add_le_add lowerTotal high
    rw [rough_eq last]
    have paidInt : ((∑ i∈Icc (742/4) ((3626-1)/4),
      min (price i) (markedBitWords (expandQuarter output) (offset h) 742 3626 i) : ℕ):ℤ) ≤
      ((harmonic+spatialTotal+topWord h:ℕ):ℤ) := by exact_mod_cast paid
    linarith only [paidInt,positive]

#print axioms holdsAt_of_readouts

end OppermannP2.D9TerminalFirst
