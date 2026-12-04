module

public import LegendreP2.DyadicModelInduction
public import LegendreP2.DyadicProfileReadout
public import LegendreP2.DyadicQuarterDimensions

@[expose] public section

namespace LegendreP2.DyadicBlockMachine.PriceWords
open Finset BlockSieve Rosser Rosser.Groups DoubleMark
noncomputable section

/-- Physical meanings of a row's two numerical tables at a given cutoff. -/
structure TablesAtCut (z : ℕ) (mask : ℕ→ℕ→Bool) (err : ℕ→ℕ) (profile : ℕ→ℕ→ℕ) (j : ℕ) : Prop where
  model : error (DyadicRosserSchedule.actualDensity mask z)
    (read (Groups.model (DyadicRosserSchedule.schedule mask z))) true j≤val (err j)
  support : ∀s,3≤s→s≤15→Groups.support CompletePrimes.score (profileSeed s)
    (DyadicRosserSchedule.schedule mask z) true j≤val (profile s j)

theorem large_at_score {a n : ℕ} (start : 80≤a) (hn : 0<n) (heightLo : (a:ℝ)≤score (n^2+2*n)) :
    1000≤n := by
  have low:=Fine.Quarter.height hn heightLo
  have b : (2:ℝ)^((80:ℝ)/8)≤(2:ℝ)^((a:ℝ)/8) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (div_le_div_of_nonneg_right (by exact_mod_cast start) (by norm_num : (0:ℝ)≤8))
  have k:=b.trans low
  norm_num [show (80:ℝ)/8=(10:ℕ) by norm_num,Real.rpow_natCast] at k
  exact_mod_cast (show (1000:ℝ)≤n by linarith only [k])

/-- The same integer fee reader works for clipped boundary blocks as well
as full prime bits, with each rectangle free to select its own method. -/
theorem fee_at_cut (theta : DyadicPrimeMass.Theta4) {C : ℝ} (hd : Cutpoints.Dusart56 C)
    {a n z Y i q j fee : ℕ} (start : 80≤a) (hn : 0<n) (heightLo : (a:ℝ)≤score (n^2+2*n))
    (cut : 212≤z) (ends : z<Y) (il : z/4 ≤ i) (iu : i < (Y+3)/4) (three : 3≤q) (top : j≤4*q)
    (mask : ℕ→ℕ→Bool) (err : ℕ→ℕ) (profile : ℕ→ℕ→ℕ) (table : TablesAtCut z mask err profile j)
    (method : (r:ℕ)→Method i r) (cell : ℕ→ℕ) (inputs : ∀r<q-2,(method r).input)
    (prices : ∀r<q-2,(readMethod (by omega) a (supportWord profile q j r) (method r)).word≤cell r)
    (total : rowFee z Y (max z (4*i)) (min Y (4*i+4)) q (err j) cell≤fee) :
    (S:ℝ)*markRange n z Y (max z (4*i)) (min Y (4*i+4))≤(fee:ℝ)*((n:ℝ)*V (prefixPrimes z)) := by
  have ir : (53:ℝ) ≤ i:=by exact_mod_cast (show 53 ≤ i by omega)
  have c:=rowFee_sound theta hd (large_at_score start hn heightLo) (by omega : 100≤z) heightLo
    (by linarith only [ir] : 26≤(0.69:ℝ)*i) (le_max_right z (4*i))
    (by omega : min Y (4*i+4)≤4*(i+1)) (by omega) (by omega) (by omega) (min_le_left ..)
    three top mask method (supportWord profile q j) cell
    (modelWord_sound mask (by omega) table.model)
    (fun r live=>supportWord_sound mask z j r q live top profile table.support) inputs (by omega) prices
  exact c.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr total)
    (mul_nonneg (Nat.cast_nonneg n) (V_pos (fun p hp=>(mem_prefix.mp hp).1)).le))

/-- Joins rectangular and end-block bounds at any chosen split, with the
paper's actual weighted debit and a single outward-rounded integer budget. -/
theorem debit_of_split {n a Y pivot : ℕ} (hy : Dyadic.Z a<Y)
    (lp : Dyadic.Z a/4≤pivot) (up : pivot≤(Y+3)/4) (front tail : ℕ→ℕ) (budget : ℕ)
    (first : ∀i,Dyadic.Z a/4 ≤ i→i < pivot→(S:ℝ)*markRange n (Dyadic.Z a) Y
      (max (Dyadic.Z a) (4*i)) (min Y (4*i+4))≤(front i:ℝ)*(n*V (prefixPrimes (Dyadic.Z a))))
    (last : ∀i,pivot ≤ i→i < (Y+3)/4→(S:ℝ)*markRange n (Dyadic.Z a) Y
      (max (Dyadic.Z a) (4*i)) (min Y (4*i+4))≤(tail i:ℝ)*(n*V (prefixPrimes (Dyadic.Z a))))
    (fees : (∑i∈Ico (Dyadic.Z a/4) pivot,front i)+(∑i∈Ico pivot ((Y+3)/4),tail i)≤budget) :
    (S:ℝ)*(∑m∈Dyadic.survivors n a,WindowMass.weight n m*WeightedCertificate.debit Y m)≤
      (budget:ℝ)*Y*(n*V (prefixPrimes (Dyadic.Z a))) := by
  let cost:=fun i=>if i < pivot then front i else tail i
  have both:=whole_mark_bound (n:=n) hy.le cost (scale:=(n:ℝ)*V (prefixPrimes (Dyadic.Z a))) (by
    intro i l u
    by_cases p : i < pivot
    · simpa only [cost,if_pos p] using first i l p
    · simpa only [cost,if_neg p] using last i (le_of_not_gt p) u)
  have fw : (∑i∈Ico (Dyadic.Z a/4) pivot,cost i)=∑i∈Ico (Dyadic.Z a/4) pivot,front i :=
    sum_congr rfl (fun i hi=>if_pos (mem_Ico.mp hi).2)
  have tw : (∑i∈Ico pivot ((Y+3)/4),cost i)=∑i∈Ico pivot ((Y+3)/4),tail i :=
    sum_congr rfl (fun i hi=>if_neg (not_lt.mpr (mem_Ico.mp hi).1))
  have cap : (∑i∈Ico (Dyadic.Z a/4) ((Y+3)/4),cost i)≤budget:=by
    rw [←sum_Ico_consecutive cost lp up,fw,tw];exact fees
  have sn:=mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (V_pos (fun p (hp:p∈prefixPrimes (Dyadic.Z a))=>(mem_prefix.mp hp).1)).le
  have m:=both.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr cap) sn)
  have actual:=actual_markRange n a Y (by omega)
  calc
    _ ≤ (S:ℝ)*(Y*markRange n (Dyadic.Z a) Y (Dyadic.Z a) Y) :=
      mul_le_mul_of_nonneg_left actual (Nat.cast_nonneg _)
    _ = Y*((S:ℝ)*markRange n (Dyadic.Z a) Y (Dyadic.Z a) Y) := by ring
    _ ≤ (Y:ℝ)*(budget*(n*V (prefixPrimes (Dyadic.Z a)))) := mul_le_mul_of_nonneg_left m (Nat.cast_nonneg _)
    _ = _ := by ring

end
end LegendreP2.DyadicBlockMachine.PriceWords
