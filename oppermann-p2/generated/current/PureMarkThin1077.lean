import PureMarkWindow1230
import ShiftedExceptional

/-! Direct control of small short axes in the pure prime component. -/

namespace OppermannP2.PureMarkThin1077

open Finset Real
open TentTailCount (reference logReference cutoff)
open ScoreSieveShiftedMass (triangularMean shiftWidth mean_const mean_mono)
open ScoreSievePhysical (mem_markedPrimes markWeight markWeight_bounds)
open ScoreSievePhysicalAxes (ordinarySet)
open EulerScoreLaw (law)
open LegendreP2.FullScore (Cell)
open HeadTailHighMarkRemainder (boxIndex ordinaryAxis rankAt)
open MonotoneHighMarkBoxAudit (scoreBox)
open PureMarkSupport1230 (boxes pairs pairs_read primeAxis fibre_eq)
open private pairs_odd from PureMarkSupport1230
open private card_mul_cap from ShiftedExceptional

noncomputable section
open scoped Classical

def thinBoxes (n : ℕ) (terminal : ℕ → ℤ) : Finset Cell :=
  (boxes n 0.4 terminal).filter (fun k => k.2 < 4)

theorem box_sum_eq {n A B s : ℕ} {terminal : ℕ → ℤ}
    (lp : 0 < logReference n) (large : 3 ≤ cutoff n)
    (choices : ∀ q ∈ ordinarySet (reference n), ∃ w > 0, (terminal q,w) ∈ law q) :
    (∑ k ∈ thinBoxes n terminal, scoreBox (B-A) A (logReference n)
      (primeAxis n 0.4 k.1) (ordinaryAxis n k.2) HeadTailHighMarkSupport.sign (rankAt terminal) s) =
      ∑ x ∈ (pairs n s 0.4 terminal).filter (fun x => x.1.log2 < 4),
        -markWeight (logReference n) x.2 * HeadTailHighMarkSupport.sign x.1 *
          ScoreSieveOddTent.discrepancy (B-A) A (x.1*x.2) := by
  let T := (pairs n s 0.4 terminal).filter (fun x => x.1.log2 < 4)
  let f (x : Cell) :=
    -markWeight (logReference n) x.2 * HeadTailHighMarkSupport.sign x.1 *
      ScoreSieveOddTent.discrepancy (B-A) A (x.1*x.2)
  have mapTo (x : Cell) (hx : x ∈ T) : boxIndex x ∈ thinBoxes n terminal := by
    obtain ⟨pair, short⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_image_of_mem boxIndex
      (PureMarkSupport1230.pairs_sub_zero lp (by norm_num : (0:ℝ) ≤ 0.4) large pair), short⟩
  change ∑ k ∈ thinBoxes n terminal, _ = ∑ x ∈ T, f x
  rw [← sum_fiberwise_of_maps_to mapTo f]
  apply sum_congr rfl
  intro k hk
  have fibre : (T.filter fun x => boxIndex x = k) =
      (pairs n s 0.4 terminal).filter fun x => boxIndex x = k := by
    ext x
    simp only [T, mem_filter]
    constructor
    · exact fun h => ⟨h.1.1, h.2⟩
    · rintro ⟨pair, eq⟩
      have short : x.1.log2 < 4 := by
        change (boxIndex x).2 < 4
        rw [eq]
        exact (mem_filter.mp hk).2
      exact ⟨⟨pair, short⟩, eq⟩
  rw [fibre]
  let v (a : Cell) := f a.swap
  have changeAxes :
      (∑ a ∈ (pairs n s 0.4 terminal).filter (fun p => boxIndex p = k), f a) =
        ∑ a ∈ ((pairs n s 0.4 terminal).filter (fun p => boxIndex p = k)).image Prod.swap, v a := by
    rw [sum_image Prod.swap_injective.injOn]
    rfl
  rw [changeAxes, fibre_eq lp (by norm_num : (0:ℝ) ≤ 0.4) large choices k, sum_filter, sum_product, scoreBox]
  apply sum_congr rfl
  intro p _
  apply sum_congr rfl
  intro d _
  simp only [v,f,Prod.swap]
  rw [Nat.mul_comm d p]

/-- Price any signed family of short pure-mark pairs. The score test has
already selected the pairs and does not enter the direct bound. -/
theorem signed_pairs_bound {n A B : ℕ} (T : ℕ → Finset Cell)
    (hn : 2 ≤ n) (ha : n^2 ≤ A) (wide : 2 ≤ B-A) (height : 200 ≤ logReference n)
    (inside : ∀ s, ∀ x∈T s, Odd x.1 ∧ Odd x.2 ∧ (x.1:ℝ) ≤ 16 ∧
      x.2∈ScoreSievePhysical.markedPrimes (logReference n)) :
    let r := (halfRadius (B-A):ℝ)
    |triangularMean (shiftWidth (logReference n)) (fun s => ∑ x∈T s,
        -markWeight (logReference n) x.2 * HeadTailHighMarkSupport.sign x.1 *
          ScoreSieveOddTent.discrepancy (B-A) A (x.1*x.2))| ≤
      (16*exp (ScoreSieveMarked.lastHeight*logReference n))^2/(2*r) := by
  intro r
  let L := logReference n
  have lp : 0 < L := by linarith only [height]
  have rp : 0 < r := by
    dsimp [r]
    exact_mod_cast (show 0 < halfRadius (B-A) by unfold halfRadius; omega)
  have xp : 0 < reference n := by positivity
  have center : reference n/2 ≤ A := by
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    have sq : 2*n ≤ n^2 := by simpa only [pow_two] using Nat.mul_le_mul_right n hn
    exact_mod_cast (show n^2+2*n ≤ A*2 by omega)
  let N := exp (ScoreSieveMarked.lastHeight*L)
  have boxCap : 16*N ≤ reference n/2 := by
    have lhs : log ((16:ℝ)*N) = 4*log 2 + ScoreSieveMarked.lastHeight*L := by
      rw [log_mul (by norm_num : (16:ℝ) ≠ 0) (exp_pos _).ne', show (16:ℝ) = 2^4 by norm_num,
        log_pow, show log N = ScoreSieveMarked.lastHeight*L by simp [N]]
      norm_num
    apply (log_le_log_iff (by positivity [N]) (by positivity : 0 < reference n/2)).mp
    rw [lhs, log_div xp.ne' (by norm_num : (2:ℝ)≠0)]
    change _ ≤ L - log 2
    norm_num [ScoreSieveMarked.lastHeight]
    linarith only [height, log_two_lt_d9]
  have each (s : ℕ) :
      |∑ x∈T s, -markWeight L x.2 * HeadTailHighMarkSupport.sign x.1 *
        ScoreSieveOddTent.discrepancy (B-A) A (x.1*x.2)| ≤
        (16*N)^2/(2*r) := by
    have support (x : Cell) (hx : x ∈ T s) :
        0 < x.1 ∧ (x.1:ℝ) ≤ 16 ∧ 0 < x.2 ∧ (x.2:ℝ) ≤ N := by
      obtain ⟨od,op,dx,prime⟩ := inside s x hx
      exact ⟨od.pos,dx,op.pos,(mem_markedPrimes.mp prime).2.2.le⟩
    refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum ?_).trans
      (card_mul_cap (T s) (by norm_num) (exp_pos _).le rp support))
    intro x hx
    obtain ⟨od,op,_,prime⟩ := inside s x hx
    obtain ⟨d0,dmax,p0,pmax⟩ := support x hx
    have fit : x.1*x.2 ≤ A := by
      exact_mod_cast (mul_le_mul dmax pmax (Nat.cast_nonneg _) (by norm_num : (0:ℝ) ≤ 16)).trans
        (boxCap.trans center)
    have tick := (ScoreSieveOddTent.abs_discrepancy_le wide (od.mul op) (Nat.mul_pos d0 p0) fit).trans
      (min_le_right _ _)
    have mark : |markWeight L x.2| ≤ 1 := by
      obtain ⟨pos, upper⟩ := markWeight_bounds lp prime
      rw [abs_of_pos pos]
      exact upper.trans (by norm_num)
    have sgn : |HeadTailHighMarkSupport.sign x.1| ≤ 1 := by simp [HeadTailHighMarkSupport.sign]
    rw [abs_mul, abs_mul, abs_neg]
    have coef : |markWeight L x.2| * |HeadTailHighMarkSupport.sign x.1| ≤ 1 := by
      simpa using mul_le_mul mark sgn (abs_nonneg _) zero_le_one
    exact (mul_le_mul coef tick (abs_nonneg _) zero_le_one).trans_eq (by push_cast; ring)
  have Wpos : 0 < shiftWidth L := by simp [shiftWidth]
  apply abs_le.mpr
  constructor
  · rw [← mean_const Wpos (-((16*N)^2/(2*r)))]
    exact mean_mono fun u _ v _ => (abs_le.mp (each (u+v))).1
  · rw [← mean_const Wpos ((16*N)^2/(2*r))]
    exact mean_mono fun u _ v _ => (abs_le.mp (each (u+v))).2

theorem direct_on_ray {n A B : ℕ} {terminal : ℕ → ℤ}
    (hn : 2 ≤ n) (ha : n^2 ≤ A) (wide : 2 ≤ B-A) (large : 3 ≤ cutoff n)
    (height : 746 ≤ logReference n)
    (choices : ∀ q ∈ ordinarySet (reference n), ∃ w > 0, (terminal q,w) ∈ law q) :
    let L := logReference n
    let r := (halfRadius (B-A):ℝ)
    |triangularMean (shiftWidth L) (fun s => ∑ k ∈ thinBoxes n terminal,
      scoreBox (B-A) A L (primeAxis n 0.4 k.1) (ordinaryAxis n k.2)
        HeadTailHighMarkSupport.sign (rankAt terminal) s)| ≤
      (16*exp (ScoreSieveMarked.lastHeight*L))^2/(2*r) := by
  intro L r
  have lp : 0 < L := by linarith only [height]
  have read :
      (fun s => ∑ k ∈ thinBoxes n terminal, scoreBox (B-A) A L (primeAxis n 0.4 k.1)
        (ordinaryAxis n k.2) HeadTailHighMarkSupport.sign (rankAt terminal) s) =
      (fun s => ∑ x ∈ (pairs n s 0.4 terminal).filter (fun x => x.1.log2 < 4),
        -markWeight L x.2 * HeadTailHighMarkSupport.sign x.1 *
          ScoreSieveOddTent.discrepancy (B-A) A (x.1*x.2)) :=
    funext fun s => box_sum_eq (A:=A) (B:=B) (s:=s) (terminal:=terminal) lp large choices
  rw [read]
  apply signed_pairs_bound _ hn ha wide (by linarith only [height])
  intro s x hx
  obtain ⟨pair,dx⟩ := mem_filter.mp hx
  obtain ⟨od,op⟩ := pairs_odd large pair
  have prime := (pairs_read lp (by norm_num : (0:ℝ) ≤ 0.4) large pair).2.1
  have up := ((Nat.log2_eq_iff od.pos.ne').mp (rfl : x.1.log2=x.1.log2)).2.le
  have power : (2:ℕ)^(x.1.log2+1) ≤ 16 := Nat.pow_le_pow_right (by decide)
    (by omega : x.1.log2+1 ≤ 4)
  exact ⟨od,op,by exact_mod_cast up.trans power,prime⟩

#print axioms direct_on_ray

end
end OppermannP2.PureMarkThin1077
