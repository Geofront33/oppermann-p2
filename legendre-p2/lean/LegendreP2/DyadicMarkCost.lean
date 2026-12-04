module

public import LegendreP2.DyadicMethodWords
public import LegendreP2.DyadicRosserSchedule

@[expose] public section

namespace LegendreP2.DyadicBlockMachine.PriceWords
open Finset Real Rosser BlockSieve TentFourier
noncomputable section

def rowFee (z Y lo hi q err : ℕ) (cell : ℕ→ℕ) : ℕ :=
  times (DyadicPrimeMass.weightedUpper S lo hi Y) (S+err) +
    times (weightNum Y lo) (∑r∈range (q-2),times (scaled 124 (S*z) 400) (cell r))

/-- The model, support counts and chosen integer price for each cell
suffice for the fee of the actual marked prime block, at any valid row. -/
theorem rowFee_sound (theta : DyadicPrimeMass.Theta4) {C : ℝ} (hd : Cutpoints.Dusart56 C)
    {n i z Y lo hi a q level err : ℕ} (big : 1000≤n) (hz : 100≤z)
    (start : (a:ℝ)≤DoubleMark.score (n^2+2*n)) (cut : 26≤(0.69:ℝ)*i)
    (l : 4*i≤lo) (u : hi≤4*(i+1)) (ord : lo<hi) (span : hi≤lo+4)
    (logs : 26≤69*lo/400) (endpt : hi≤Y) (three : 3≤q) (top : level≤4*q)
    (mask : ℕ→ℕ→Bool) (m : (r:ℕ)→Method i r) (dens cell : ℕ→ℕ)
    (model : (evaluate (fun s=>(s.prime:ℝ)⁻¹) (DyadicRosserSchedule.schedule mask z)).upper level ≤
      V (prefixPrimes z)*val (S+err))
    (support : ∀r<q-2,∑d∈modulusBox (DyadicRosserSchedule.schedule mask z) level r,
        |modulusSign d|≤val (dens r)*(2:ℝ)^r)
    (inputs : ∀r<q-2,(m r).input) (ip : 0 < i)
    (cost : ∀r<q-2,(readMethod ip a (dens r) (m r)).word≤cell r) :
    (S:ℝ)*markRange n z Y lo hi≤(rowFee z Y lo hi q err cell:ℝ)*((n:ℝ)*V (prefixPrimes z)) := by
  let ss:=DyadicRosserSchedule.schedule mask z
  let w:=weightNum Y lo
  let mass:=DyadicPrimeMass.weightedUpper S lo hi Y
  let k:MarkChoice i:=⟨level,q,val w,val mass,val (S+err),fun r=>val (dens r),m⟩
  let normal:=scaled 124 (S*z) 400
  have caps:=marked_caps theta ord span logs endpt
  have ok : k.Valid ss z Y lo hi :=
    ⟨three,top,zero_le_val w,caps.1,caps.2,model,zero_le_val _,support,inputs⟩
  have dh : ss.Pairwise (fun a b=>b.prime<a.prime ∧ b.score≤a.score) := by
    have ps : ss.Pairwise (fun a b=>b.prime<a.prime) := List.pairwise_map.mp (DyadicRosserSchedule.decreasing mask z)
    have ls:=DyadicRosserSchedule.ord mask z
    rw [List.pairwise_iff_getElem] at ps ls ⊢
    intro x y hx hy lt;exact ⟨ps x y hx hy lt,ls x y hx hy lt⟩
  have sc (s : SieveStep) (hs : s∈ss) : s.prime^4≤2^s.score := by
    have lab:=DyadicRosserSchedule.label hs
    exact (DyadicRosserSchedule.score_iff lab.1.pos).mp lab.2.1.le
  have hscale:=height_of_score (by omega : 0<n) start
  have act:=local_candidate theta hd big hz cut l u hscale ss dh
    (fun _ hs=>DyadicRosserSchedule.pr hs) sc (DyadicRosserSchedule.nd mask z)
    (DyadicRosserSchedule.primeSet mask (by omega)) k ok
  let v:=(n:ℝ)*V (prefixPrimes z)
  have v0 : 0≤v:=mul_nonneg (Nat.cast_nonneg n) (V_pos (fun p hp=>(mem_prefix.mp hp).1)).le
  have vert : 124*(z:ℝ)/400≤val normal := by
    have s:=val_scaled 124 (S*z) (by decide : 0<400)
    apply le_trans _ s;norm_num [val,S];linarith
  have one (r : ℕ) (hr : r∈range (q-2)) :
      124*(z:ℝ)/400*(m r).bound ((a:ℝ)/4) (pow2 ((a:ℝ)/4/2)) (val (dens r))≤val (times normal (cell r)) := by
    let bd:=readMethod ip a (dens r) (m r)
    have nc : val bd.word≤val (cell r):=div_le_div_of_nonneg_right (Nat.cast_le.mpr (cost r (mem_range.mp hr))) (Nat.cast_nonneg S)
    exact (mul_le_mul vert (bd.le.trans nc) bd.nonneg (zero_le_val _)).trans (val_times ..)
  have budget := sum_le_sum one
  simp only [←mul_sum] at budget
  have addval (f : ℕ→ℕ) : (∑r∈range (q-2),val (f r))=val (∑r∈range (q-2),f r) := by
    unfold val;rw [Nat.cast_sum,sum_div]
  rw [addval] at budget
  have lim : k.cost z ((a:ℝ)/4)≤val (rowFee z Y lo hi q err cell) := by
    unfold rowFee;rw [val_add]
    change val mass*val (S+err)+val w*(124*z/400)*_≤_
    rw [mul_assoc]
    exact add_le_add (val_times ..) ((mul_le_mul_of_nonneg_left budget (zero_le_val w)).trans (val_times ..))
  have upper:=act.trans (mul_le_mul_of_nonneg_right lim v0)
  exact (mul_le_mul_of_nonneg_left upper (Nat.cast_nonneg S)).trans_eq (by unfold val;field_simp [(show 0<(S:ℝ) by norm_num [S]).ne'])

end
end LegendreP2.DyadicBlockMachine.PriceWords
